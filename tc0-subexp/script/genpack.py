#!/usr/bin/env python3
"""genpack.py: the boilerplate of a pack, from the declaration of the library.

A derivation-producing theorem of the arithmetic package has the form

    theorem NAME : ∃ c : ℕ, ∀ {V : Type u} BINDERS, HYP → … → CONCL := by PROOF

with CONCL one of `(LAW).Derivable d s`, `DerivesEach hyps d s Ps`, `Derives hyps d s P`.
In the uniform development it is stated four times (pack, generator, statement with the
generator named, recovered statement of the library) and its proof is the proof of the library
after fixed renamings. This script writes all of it, and with `--cert` the certificate of
polynomial time (proved by `bitseq_cert`):

    python3 script/genpack.py [--cert] [--only-cert] LIBFILE.lean NAME [NAME …] > OUT.lean

What is produced for `uaddCommLaw_derivable`:

    def uaddCommLaw.pack (τ : TautFam) (κ : CarryFam.{u}) : {ρ : (V : Type u) → … // … → ∃ c, …}
    def uaddCommLaw.gen τ κ V X Y n := (uaddCommLaw.pack τ κ).1 V X Y n
    theorem uaddCommLaw_realized (hτ) (hκ) : ∃ c, ∀ …, (…).Realized (uaddCommLaw.gen τ κ V X Y n) …
    theorem uaddCommLaw_derivable' : type_of% @uaddCommLaw_derivable.{u}
    theorem uaddCommLaw.gen_polyTime …            (with --cert; in a section with a model)

Rules (all textual; the output is checked by Lean, not by this script):

* data of the generator = the explicit binders that occur in the subject of the conclusion (the
  law, or the list of sequents), plus one list of derivations for every hypothesis that is a
  `DerivesEach` / `Derives` judgement (an implicit binder `{π₁ …}` in front of the binders of
  the library, so that the binders of the proof do not move); everything else (bounds,
  hypotheses) stays under `∃ c, ∀`;
* parameters: `τ` (generators of the small-tautology lemma) if the proof uses a step from an
  abstract law, `κ` (generator of the carry recurrence) if it uses `carryRec_derivesEach`, and
  the parameters of every called theorem of the same form (`obtain ⟨c, hc⟩ := callee.{u}`), which
  must have been ported under the name that this script gives it;
* the proof: `DerivesEach.x` → `RealizesEach.x`, `Derives.x` → `Realizes.x`,
  `Law.Derivable.x` → `Law.Realized.x`, a judgement in the type of a `have` gets `_` as its
  realizer, `x_derives` / `x_derivesEach` / `x_derivable` → `x_realizes` / `x_realizesEach` /
  `x_realized`, `derives_x` → `realizes_x`, `Law.step_of_abstract _` →
  `Law.realizes_step_of_abstract (hτ _) _`, and the renamings given by `--rename OLD=NEW`.

What it cannot do (printed as warnings on stderr where it can be detected):

* statements of another form (no constant in front; variables declared by `variable`);
* proofs by induction or by cases on the data, membership-driven families
  (`obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h`), local witnesses, `DerivesEach.of_subset`: the
  renamed proof does not compile and has to be redesigned (`P1.md` Section 4, `P2.md` Section 4);
* lines of the proof that exceed 100 characters after the indentation by two more spaces are
  re-wrapped only at a top-level space; a line without one is reported;
* the certificate hypotheses about a called generator are derived from the call sites
  `h _ A B …` of a called theorem whose statement is in LIBFILE (or `--lib`); others are left
  out and reported, and so are those of a called theorem that takes derivations of premises
  (its generator is applied to generators; unfold it in the certificate by hand);
* the hypotheses of a certificate that the proof does not use are not removed.
"""
import argparse
import re
import sys
import textwrap

OPEN, CLOSE = "([{⟨", ")]}⟩"
WIDTH = 100


def warn(msg):
    print("genpack: " + msg, file=sys.stderr)


def match_paren(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] in OPEN:
            depth += 1
        elif s[j] in CLOSE:
            depth -= 1
            if depth == 0:
                return j
    raise ValueError("unbalanced: " + s[i:i + 40])


def split_top(s, sep):
    """Split at the top-level occurrences of `sep` (a string; ' ' splits at runs of spaces)."""
    parts, cur, depth, i = [], [], 0, 0
    while i < len(s):
        ch = s[i]
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        if depth == 0 and s.startswith(sep, i):
            parts.append("".join(cur).strip())
            cur = []
            i += len(sep)
            continue
        cur.append(ch)
        i += 1
    parts.append("".join(cur).strip())
    return [p for p in parts if p] if sep == " " else parts


def has_word(name, text):
    return re.search(r"(?<![\w'.])" + re.escape(name) + r"(?![\w'])", text) is not None


def sub_word(name, repl, text):
    return re.sub(r"(?<![\w'.])" + re.escape(name) + r"(?![\w'])", lambda _: repl, text)


def fill(text, indent, cont=None, width=WIDTH):
    """Break `text` at top-level spaces so that no line exceeds `width`."""
    cont = indent + 2 if cont is None else cont
    words = split_top(text, " ")
    lines, cur, ind = [], "", indent
    for w in words:
        if cur and ind + len(cur) + 1 + len(w) > width:
            lines.append(" " * ind + cur)
            cur, ind = "", cont
        if not cur and ind + len(w) > width and w[0] in OPEN and w[-1] in CLOSE and \
                " " in w and match_paren(w, 0) == len(w) - 1:
            sub = fill(w[1:-1], ind, cont + 2, width - 1).split("\n")
            sub[0] = " " * ind + w[0] + sub[0].lstrip()
            lines.extend(sub[:-1])
            cur, ind = sub[-1].lstrip() + w[-1], len(sub[-1]) - len(sub[-1].lstrip())
            if len(sub) == 1:
                ind = len(sub[0]) - len(sub[0].lstrip())
                cur = sub[0].lstrip() + w[-1]
            continue
        cur = (cur + " " + w) if cur else w
    lines.append(" " * ind + cur)
    return "\n".join(lines)


def prose(text, indent=2, cont=4, width=WIDTH):
    """Wrap a line of prose (the statement of a blueprint entry)."""
    return textwrap.fill(text, width=width, initial_indent=" " * indent,
                         subsequent_indent=" " * cont, break_long_words=False,
                         break_on_hyphens=False)


def fill_items(items, indent, width=WIDTH):
    """Pack whole items (hypotheses followed by an arrow, types) on lines."""
    lines, cur = [], ""
    for it in items:
        if cur and indent + len(cur) + 1 + len(it) > width:
            lines.append(" " * indent + cur)
            cur = it
        else:
            cur = (cur + " " + it) if cur else it
        if indent + len(cur) > width:
            lines.append(fill(cur, indent))
            cur = ""
    if cur:
        lines.append(" " * indent + cur)
    return "\n".join(lines)


class Thm:
    """A parsed theorem `NAME : ∃ c : ℕ, ∀ {V : Type u} BINDERS, HYPS → CONCL`."""

    def __init__(self, name, stmt, proof, tactic, path):
        self.name, self.proof, self.tactic, self.path = name, proof, tactic, path
        m = re.match(r"(?:theorem|lemma)\s+\S+\s*:\s*∃ c : ℕ, ∀ \{V : Type u\}\s*(.*)$", stmt)
        if not m:
            raise ValueError(f"{name}: not of the form `∃ c : ℕ, ∀ {{V : Type u}} …`")
        rest, i = m.group(1), 0
        self.binders = []  # (name, type, bracket)
        while rest[i] in "({":
            j = match_paren(rest, i)
            names, ty = rest[i + 1:j].split(" : ", 1)
            for n in names.split():
                self.binders.append((n, ty.strip(), rest[i]))
            i = j + 1
            while rest[i] == " ":
                i += 1
        if rest[i] != ",":
            raise ValueError(f"{name}: binders not followed by a comma")
        parts = split_top(rest[i + 1:].strip(), "→")
        self.hyps, concl = parts[:-1], parts[-1]
        if concl.startswith("(") and concl[match_paren(concl, 0) + 1:].startswith(".Derivable "):
            j = match_paren(concl, 0)
            self.kind, self.subject = "law", concl[1:j]
            self.bounds = concl[j + 1 + len(".Derivable "):]
        else:
            args = split_top(concl, " ")
            if args[0] not in ("DerivesEach", "Derives") or len(args) != 5:
                raise ValueError(f"{name}: conclusion not recognised: {concl}")
            self.kind = "each" if args[0] == "DerivesEach" else "one"
            self.subject, self.args = args[4], args[1:]
        self.data = [(n, t) for (n, t, b) in self.binders if b == "(" and has_word(n, self.subject)]
        # the premises that are judgements get a realizer
        self.prem = []  # (index of the hypothesis, name of the realizer, its type)
        for k, h in enumerate(self.hyps):
            if h.startswith("DerivesEach ") or h.startswith("Derives "):
                sub = "₁₂₃₄₅₆₇₈₉"[len(self.prem)]
                ty = "List (Derivation V)" if h.startswith("DerivesEach ") else "Derivation V"
                self.prem.append((k, "π" + sub, ty))
        self.res = "Derivation V" if self.kind == "one" else "List (Derivation V)"
        base = re.sub(r"_(derivable|derivesEach|derives)$", "", name)
        if base == name:
            warn(f"{name}: name without the suffix _derivable / _derivesEach / _derives")
        self.base = base
        self.real = base + {"law": "_realized", "each": "_realizesEach", "one": "_realizes"}[self.kind]
        self.callees = re.findall(r":= ([\w'.]+?)\.\{u\}", "\n".join(proof))
        self.params = None

    # ---- pieces of text -------------------------------------------------------------------
    def all_data(self):
        return self.data + [(n, t) for (_, n, t) in self.prem]

    def binder_text(self):
        groups, last = [], None
        items = [(n, t, "{") for (_, n, t) in self.prem] + list(self.binders)
        for (n, t, b) in items:
            if last and last[1] == t and last[2] == b:
                last[0].append(n)
            else:
                last = ([n], t, b)
                groups.append(last)
        return " ".join(f"{b}{' '.join(ns)} : {t}{')' if b == '(' else '}'}" for (ns, t, b) in groups)

    def hyp_text(self):
        hs = list(self.hyps)
        for (k, n, _) in self.prem:
            h = hs[k]
            hs[k] = ("RealizesEach " if h.startswith("DerivesEach ") else "Realizes ") + n + \
                h[h.index(" "):]
        return hs

    def concl_text(self, gen):
        if self.kind == "law":
            return f"({self.subject}).Realized ({gen}) {self.bounds}"
        head = "RealizesEach" if self.kind == "each" else "Realizes"
        return f"{head} ({gen}) " + " ".join(self.args)

    def statement(self, gen, indent):
        """`∃ c : ℕ, ∀ {V : Type u} …, … → …` wrapped, first line at `indent`. The realizers of
        the premises are implicit binders in front of the binders of the library, so that the
        binders of the proof stay as they are (`fun hyps X … =>`)."""
        out = [fill("∃ c : ℕ, ∀ {V : Type u} " + self.binder_text() + ",", indent)]
        hs = self.hyp_text()
        if hs:
            out.append(fill_items([h + " →" for h in hs], indent + 2))
        out.append(fill(self.concl_text(gen), indent + 4))
        return "\n".join(out)


def extract(path, name):
    lines = open(path, encoding="utf-8").read().split("\n")
    pat = re.compile(r"^(?:theorem|lemma)\s+" + re.escape(name) + r"(?![\w'.])")
    for k, line in enumerate(lines):
        if pat.match(line):
            break
    else:
        return None
    stmt, j = [], k
    while True:
        m = re.search(r":=\s*(by)?\s*$", lines[j])
        if m:
            stmt.append(lines[j][:m.start()])
            tactic = bool(m.group(1))
            break
        stmt.append(lines[j])
        j += 1
    proof, j = [], j + 1
    while j < len(lines) and (lines[j].startswith(" ") or (
            lines[j] == "" and j + 1 < len(lines) and lines[j + 1].startswith(" "))):
        proof.append(lines[j])
        j += 1
    return Thm(name, " ".join(x.strip() for x in stmt), proof, tactic, path)


PARAM = {"τ": ("(τ : TautFam)", "{τ : TautFam}", "∀ q, IsTautGen (τ q)", "hτ", "exists_tautFam"),
         "κ": ("(κ : CarryFam.{u})", "{κ : CarryFam.{u}}", "IsCarryRecGen κ", "hκ",
               "exists_isCarryRecGen.{u}")}
# parameters of the theorems that the pilot ported by hand
KNOWN = {"carryRec_derivesEach": ["κ"], "uaddCongrLaw_derivable": ["τ", "κ"],
         "uaddCongr_derivesEach": ["τ", "κ"]}
TAUT = re.compile(r"step_of_abstract|derivable_of_abstract|derivable_of_valid|Derives\.of_valid")


class Gen:
    def __init__(self, libs, renames=()):
        self.libs, self.thms, self.renames = libs, {}, list(renames)

    def find(self, name):
        if name not in self.thms:
            self.thms[name] = None
            for lib in self.libs:
                try:
                    t = extract(lib, name)
                except ValueError as e:
                    warn(str(e))
                    t = None
                if t:
                    self.thms[name] = t
                    break
        return self.thms[name]

    def params(self, name):
        if name in KNOWN:
            return KNOWN[name]
        t = self.find(name)
        if t is None:
            warn(f"callee {name}: statement not found; both parameters assumed")
            return ["τ", "κ"]
        if t.params is None:
            ps = set()
            if TAUT.search("\n".join(t.proof)):
                ps.add("τ")
            for c in t.callees:
                ps.update(self.params(c))
            t.params = [p for p in ("τ", "κ") if p in ps]
        return t.params

    def callee_expr(self, name):
        if name == "carryRec_derivesEach":
            return "hκ"
        t = self.find(name)
        real = t.real if t else re.sub(r"_derivesEach$", "_realizesEach",
                                        re.sub(r"_derivable$", "_realized", name))
        return " ".join([real] + [PARAM[p][3] for p in self.params(name)])

    # ---- the proof ------------------------------------------------------------------------
    def port_proof(self, t):
        out, touched = [], 0
        flags = self.comment_flags(t.proof)
        for line, is_comment in zip(t.proof, flags):
            new = re.sub(r":= ([\w'.]+?)\.\{u\}", lambda m: ":= " + self.callee_expr(m.group(1)), line)
            new = new.replace("Law.Derivable.", "Law.Realized.")
            new = re.sub(r"\bLaw\.step_of_abstract _", "Law.realizes_step_of_abstract (hτ _) _", new)
            new = re.sub(r"\bDerivesEach\.", "RealizesEach.", new)
            new = re.sub(r"\bDerivesAll\.", "RealizesAll.", new)
            new = re.sub(r"(?<![\w.])Derives\.", "Realizes.", new)
            new = re.sub(r"\bDerivesEach(?= )", "RealizesEach _", new)
            new = re.sub(r"(?<![\w.])Derives(?= )", "Realizes _", new)
            new = re.sub(r"\.Derivable(?= )", ".Realized _", new)
            new = re.sub(r"(\w)_derivesEach\b", r"\1_realizesEach", new)
            new = re.sub(r"(\w)_derives\b", r"\1_realizes", new)
            new = re.sub(r"(\w)_derivable\b", r"\1_realized", new)
            new = re.sub(r"(?<![\w.'])derives_(?=\w)", "realizes_", new)
            for old_name, new_name in self.renames:
                new = sub_word(old_name, new_name, new)
            touched += (new != line) and not is_comment
            if not new.strip():
                out.append("")
                continue
            new = "  " + new
            if len(new) > WIDTH:
                ind = len(new) - len(new.lstrip())
                wrapped = fill(new.strip(), ind, ind if new.strip()[0].isupper() or
                               new.lstrip().startswith(("$", "\\")) else ind + 2)
                if max(len(x) for x in wrapped.split("\n")) > WIDTH:
                    warn(f"{t.name}: a line of the proof exceeds {WIDTH} characters: {new.strip()[:50]}…")
                new = wrapped
            out.append(new)
        code = "\n".join(x for x, c in zip(t.proof, flags) if not c)
        for bad, why in ((r"(?m)^\s*induction\b", "an induction"),
                         (r"(?m)^\s*(rcases|cases|by_cases)\b", "a case distinction"),
                         (r"List\.mem_map\.1|mem_flatMap\.1", "a membership-driven family"),
                         (r"\.of_subset\b", "of_subset (no generator)")):
            if re.search(bad, code):
                warn(f"{t.name}: the proof contains {why}: expect manual work")
        return out, touched

    # ---- the four declarations ------------------------------------------------------------
    def emit(self, name):
        t = self.find(name)
        if t is None:
            raise SystemExit(f"genpack: {name} not found or not of the supported form")
        ps = self.params(name)
        pexp = " ".join(PARAM[p][0] for p in ps)
        pimp = " ".join(PARAM[p][1] for p in ps)
        pargs = "".join(" " + p for p in ps)
        phyps = [PARAM[p][2] for p in ps]
        hnames = [PARAM[p][3] for p in ps]
        data = t.all_data()
        dnames = " ".join(n for n, _ in data)
        rho_items = ["(V : Type u) →"] + [ty + " →" for _, ty in data] + [t.res + " //"]
        proof, touched = self.port_proof(t)
        lib = t.path.split("TC0SubExp/")[-1]
        o = []
        o.append(fill(f"/-- `{name}` (`{lib}`) with the derivations named: a pack with a constant "
                      "in front. The proof is the proof of the library after renaming. -/", 0, 0))
        o.append(fill(f"def {t.base}.pack {pexp} :".replace("  ", " "), 0, 4))
        o.append("    {ρ : " + fill_items(rho_items, 9).lstrip())
        if phyps:
            o.append(fill(" ".join(("(" + h + ")" if h.startswith("∀") else h) + " →" for h in phyps), 6))
        o.append(t.statement(f"ρ V {dnames}", 6) + "} :=")
        lam = f"fun {' '.join(hnames)} => " if hnames else ""
        if t.tactic:
            o.append(f"  ⟨_, {lam}by")
        else:
            o.append(f"  ⟨_, {lam.rstrip()}" if lam else "  ⟨_,")
        o.append("\n".join(proof) + "⟩")
        o.append("")
        o.append(f"/-- The generator of `{t.base}.pack`. -/")
        groups = []
        for n, ty in data:
            if groups and groups[-1][1] == ty:
                groups[-1][0].append(n)
            else:
                groups.append(([n], ty))
        dbind = " ".join(f"({' '.join(ns)} : {ty})" for ns, ty in groups)
        head = f"def {t.base}.gen {pexp} (V : Type u) {dbind} :".replace("  ", " ")
        if len(head) + len(t.res) + 4 <= WIDTH:
            o.append(f"{head} {t.res} :=")
        else:
            o.append(fill(head, 0, 4) + f"\n    {t.res} :=")
        o.append(f"  ({t.base}.pack{pargs}).1 V {dnames}")
        o.append("")
        o.append(f"/-- `{name}` with the generator named. -/")
        esc = name.replace("_", "\\_")
        slug = re.sub(r"[^a-z0-9]+", "-", t.base.lower())
        o.append(f'@[blueprint "uni:{slug}-realized"')
        o.append(prose(f"(statement := /-- The statement `{esc}` of the library with its "
                       "derivations named: the generator of this pack, a function of the data of the "
                       "statement and not of its bounds, realizes it, relative to the generators "
                       "that are its parameters. -/)]"))
        hb = " ".join(f"({PARAM[p][3]} : {PARAM[p][2]})" for p in ps)
        o.append(fill(f"theorem {t.real} {pimp} {hb} :".replace("  ", " "), 0, 4))
        o.append(t.statement(f"{t.base}.gen{pargs} V {dnames}", 4) + " :=")
        o.append(f"  ({t.base}.pack{pargs}).2" + "".join(" " + h for h in hnames))
        expl = [n for (n, _, b) in t.binders if b == "("]
        o.append("")
        o.append(f"/-- The statement of the library, `{name}`, from the pack. -/")
        o.append(f"theorem {name}' : type_of% @{name}.{{u}} :=")
        for p in ps:
            o.append(f"  let ⟨_, {PARAM[p][3]}⟩ := {PARAM[p][4]}")
        o.append(f"  let ⟨c, hc⟩ := {t.real}" + "".join(" " + h for h in hnames))
        hs = [f"h{k + 1}" for k in range(len(t.hyps))]
        args = " ".join(expl + hs)
        o.append(fill(f"⟨c, fun {args} =>", 2, 4))
        for (k, _, _) in t.prem:
            ex = "exists_realizesEach" if t.hyps[k].startswith("DerivesEach ") else "exists_realizes"
            o.append(f"    let ⟨_, {hs[k]}⟩ := {hs[k]}.{ex}")
        back = {"law": "derivable", "each": "derivesEach", "one": "derives"}[t.kind]
        o.append(fill(f"(hc {args}).{back}⟩", 4))
        flags = self.comment_flags(t.proof)
        n_proof = sum(1 for x, c in zip(t.proof, flags) if x.strip() and not c)
        warn(f"{name}: parameters {ps or 'none'}, data ({dnames}); proof lines without comments: "
             f"{n_proof}, changed by the renaming: {touched}")
        return "\n".join(o)

    @staticmethod
    def comment_flags(lines):
        """For each line of a proof: is it part of a comment (`/-- … -/` block or `--` line)?"""
        flags, inside = [], False
        for x in lines:
            s = x.strip()
            if inside:
                flags.append(True)
                inside = not s.endswith("-/")
            elif s.startswith("/-"):
                flags.append(True)
                inside = not s.endswith("-/")
            else:
                flags.append(s.startswith("--"))
        return flags

    # ---- the certificate ------------------------------------------------------------------
    def cert(self, name):
        t = self.find(name)
        ps = self.params(name)
        pexp = " ".join(PARAM[p][0].replace(".{u}", ".{0}") for p in ps)
        pargs = "".join(" " + p for p in ps)
        data = t.all_data()
        binds, hyps, app = [], [], []
        for n, ty in data:
            tyW = sub_word("V", "U", ty)
            binds.append((n, f"α → {tyW}"))
            if ty == "BitSeq V":
                hyps.append(f"(h{n} : PolyTime fun p : α × ℕ => {n} p.1 p.2)")
            else:
                hyps.append(f"(h{n} : PolyTime {n})")
            app.append(f"({n} x)")
        # hypotheses about the called generators, from the call sites
        text = "\n".join(t.proof)
        seen, k = [], 0
        for m in re.finditer(r"obtain ⟨[\w']+, ([\w']+)⟩ := ([\w'.]+?)\.\{u\}", text):
            hname, callee = m.group(1), m.group(2)
            c = self.find(callee)
            if c is None:
                warn(f"{name}: certificate hypotheses for the callee {callee} left out")
                continue
            if c.prem:
                warn(f"{name}: the callee {callee} takes derivations of premises; its generator "
                     "has to be unfolded in the certificate by hand, hypotheses left out")
                continue
            cps = self.params(callee)
            genc = "κ" if callee == "carryRec_derivesEach" else \
                f"{c.base}.gen" + "".join(" " + p for p in cps)
            expl = [(n, ty) for (n, ty, b) in c.binders if b == "("]
            for cm in re.finditer(r"(?<![\w'.])" + re.escape(hname) + r" (?=([^\n]*))", text):
                args = split_top(cm.group(1), " ")
                if len(args) < len(expl):
                    warn(f"{name}: call of {hname} continues on the next line; hypothesis left out")
                    continue
                inst, idx, comps = [], 0, ["α"]
                for (bn, bty), a in zip(expl, args):
                    if (bn, bty) not in c.data:
                        continue
                    a = a.strip("()") if a.startswith("(") and match_paren(a, 0) == len(a) - 1 else a
                    if bty == "BitSeq V":
                        for n, _ in data:
                            a = sub_word(n, f"({n} p.1)", a)
                        inst.append(a if re.fullmatch(r"\([\w']+ p\.1\)", a) else f"({a})")
                    else:
                        idx += 1
                        comps.append(sub_word("V", "U", bty))
                        inst.append("?")
                proj = ["p.2"] if idx == 1 else \
                    ["p.2" + ".2" * j + (".1" if j < idx - 1 else "") for j in range(idx)]
                it = iter(proj)
                inst = [next(it) if a == "?" else a for a in inst]
                h = f"PolyTime fun p : {' × '.join(comps)} => {genc} U {' '.join(inst)}"
                if h not in seen:
                    seen.append(h)
        for h in seen:
            k += 1
            hyps.append(f"(hg{'₁₂₃₄₅₆₇₈₉'[k - 1]} : {h})")
        groups = []
        for n, ty in binds:
            if groups and groups[-1][1] == ty:
                groups[-1][0].append(n)
            else:
                groups.append(([n], ty))
        bind = " ".join("{" + " ".join(ns) + " : " + ty + "}" for ns, ty in groups)
        o = [f"/-- Certificate of `{t.base}.gen`: polynomial time in every model for the law tools,",
             "relative to certificates of the called generators on the operands. -/"]
        esc = name.replace("_", "\\_")
        slug = re.sub(r"[^a-z0-9]+", "-", t.base.lower())
        o.append(f'@[blueprint "uni:{slug}-gen-poly-time"')
        o.append(prose(f"(statement := /-- The generator of `{esc}` is polynomial-time, in every "
                       "model of polynomial-time computation for the law tools, if the bits of its "
                       "operands are polynomial-time functions of the input and of the position (in "
                       "unary) and the generators that it calls are polynomial-time on the operands "
                       "that occur. -/)]"))
        o.append(fill(f"theorem {t.base}.gen_polyTime {pexp} {bind} {' '.join(hyps)} :"
                      .replace("  ", " "), 0, 4))
        o.append(fill(f"PolyTime (fun x => {t.base}.gen{pargs} U {' '.join(app)}) := by", 4))
        o.append(f"  bitseq_cert [{t.base}.gen, {t.base}.pack]")
        return "\n".join(o)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("libfile")
    ap.add_argument("names", nargs="+")
    ap.add_argument("--lib", action="append", default=[], help="further library files (callees)")
    ap.add_argument("--cert", action="store_true", help="also write the certificates")
    ap.add_argument("--only-cert", action="store_true", help="write the certificates only")
    ap.add_argument("--wrap", metavar="TITLE", help="write a whole module with this title")
    ap.add_argument("--import", dest="imports", action="append", default=[],
                    help="import of the module written with --wrap")
    ap.add_argument("--rename", action="append", default=[], metavar="OLD=NEW",
                    help="a further renaming in the proofs (a lemma ported by hand under a name "
                         "that the rules do not give)")
    a = ap.parse_args()
    g = Gen([a.libfile] + a.lib, [r.split("=", 1) for r in a.rename])
    blocks = []
    for n in a.names:
        if not a.only_cert:
            blocks.append(g.emit(n))
        if a.cert or a.only_cert:
            blocks.append(g.cert(n))
    body = "\n\n".join(blocks)
    if a.wrap:
        cmd = " ".join(["python3 script/genpack.py"] + [x if " " not in x else f'"{x}"'
                                                         for x in sys.argv[1:]])
        head = "\n".join(f"import {m}" for m in a.imports) + "\n\n/-!\n# " + a.wrap + "\n\n"
        head += fill("Written by `script/genpack.py` from the declarations "
                     + ", ".join(f"`{n}`" for n in a.names) + " of the library. "
                     "The command:", 0, 0) + "\n\n" + fill("`" + cmd + "`", 0, 0) + "\n-/\n\n"
        head += "namespace TC0SubExp\n\n" + ("" if a.only_cert else "universe u\n\n")
        head += "open Formula PTK\n\nnamespace ArithImpl\n\n"
        if a.only_cert:
            head += "variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]\n\n"
        body = head + body + "\n\nend ArithImpl\n\nend TC0SubExp"
    print(body)


if __name__ == "__main__":
    main()
