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
            sub = fill(w[1:-1], ind, cont + 2, width - 2).split("\n")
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


JUDG_PREFIXES = ("PTK.", "")


def judg_kind(h):
    """`each` / `one` if the type `h` is a `DerivesEach …` / `Derives …` judgement, else None."""
    h = h.strip()
    for p in JUDG_PREFIXES:
        if h.startswith(p + "DerivesEach "):
            return "each"
        if h.startswith(p + "Derives "):
            return "one"
    return None


def strip_outer(s):
    """`s` without the parentheses that wrap all of it."""
    s = s.strip()
    while s.startswith("(") and match_paren(s, 0) == len(s) - 1:
        s = s[1:-1].strip()
    return s


def first_top(s, ch):
    """Index of the first top-level occurrence of the character `ch` in `s`, or -1."""
    depth = 0
    for j, c in enumerate(s):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif c == ch and depth == 0:
            return j
    return -1


def judg_tail(h):
    """A premise `[∀ x < b,] … [p →] … J` with a judgement J at its tail (genpack2, U3 part S):
    returns (kind, spine, s, pos), `spine` the list of the successive prefix items (`var` with
    its name, `cond` for a bound or a hypothesis), `s` the premise without outer parentheses and
    `pos` the start of J in `s`; None if the premise has another form."""
    s = strip_outer(h)
    pos, spine = 0, []
    while True:
        rest = s[pos:]
        k = judg_kind(rest)
        if k and first_top(rest, "→") < 0:
            return k, spine, s, pos
        if rest.startswith("∀ "):
            j = first_top(rest, ",")
            if j < 0:
                return None
            spec = rest[2:j].strip()
            if spec[0] in "([{":
                return None
            m = re.match(r"([\w'₀-₉ ]+?)(?: ([<≤>≥∈∉]) (.*))?$", spec)
            if not m:
                return None
            for n in m.group(1).split():
                spine.append(("var", n, m.group(2), (m.group(3) or "").strip()))
            if m.group(2):
                spine.append(("cond", f"{m.group(1).split()[-1]} {m.group(2)} {m.group(3)}"))
            pos += j + 1
            while pos < len(s) and s[pos] == " ":
                pos += 1
            continue
        j = first_top(rest, "→")
        if j < 0:
            return None
        spine.append(("cond", rest[:j].strip()))
        pos += j + 1
        while pos < len(s) and s[pos] == " ":
            pos += 1


def realize_premise(h, name):
    """The premise `h` with its judgement realized: `Derives hyps …` becomes `Realizes (name x…)
    hyps …` (also under `∀ x ∈ l,` and `p →`); returns (text, kind, spine)."""
    jk = judg_kind(h)
    if jk and first_top(h.strip(), "→") < 0:
        t = h.strip()
        return ("RealizesEach " if jk == "each" else "Realizes ") + name + t[t.index(" "):], jk, []
    k, spine, s, pos = judg_tail(h)
    vars_ = [x[1] for x in spine if x[0] == "var"]
    arg = f"({name} {' '.join(vars_)})" if vars_ else name
    j = s[pos:]
    new = s[:pos] + ("RealizesEach " if k == "each" else "Realizes ") + arg + j[j.index(" "):]
    wrapped = h.strip().startswith("(") and strip_outer(h) != h.strip()
    return ("(" + new + ")" if wrapped else new), k, spine


def parse_group(s, i):
    """One binder group `(a b : T)`, `{a : T}`, `[T]` at s[i]; returns (list of binders, next i)."""
    j = match_paren(s, i)
    inner = s[i + 1:j]
    if s[i] == "[":
        return [("_inst", inner.strip(), "[")], j + 1
    if " : " not in inner:
        raise ValueError("binder without type: " + inner[:40])
    names, ty = inner.split(" : ", 1)
    return [(n, ty.strip(), s[i]) for n in names.split()], j + 1


def parse_binders(s):
    """Leading binder groups of `s`; returns (binders, rest)."""
    out, i = [], 0
    while i < len(s) and s[i] in "({[":
        g, i = parse_group(s, i)
        out += g
        while i < len(s) and s[i] == " ":
            i += 1
    return out, s[i:]


def parse_forall(s):
    """`∀ binders, rest` -> (binders, rest)."""
    s = s[2:].lstrip()
    if s[0] in "({[":
        out, rest = parse_binders(s)
        if not rest.startswith(","):
            raise ValueError("binders not followed by a comma")
        return out, rest[1:].strip()
    m = re.match(r"([\w'₀-₉ ]+?) : ", s)
    if not m:
        raise ValueError("unsupported bare binder: " + s[:30])
    names, i, depth = m.group(1).split(), m.end(), 0
    j = i
    while j < len(s):
        if s[j] in OPEN:
            depth += 1
        elif s[j] in CLOSE:
            depth -= 1
        elif s[j] == "," and depth == 0:
            break
        j += 1
    ty = s[i:j].strip()
    return [(n, ty, "(") for n in names], s[j + 1:].strip()


class Rec:
    """A theorem as found in a library file."""

    def __init__(self, token, ns, stmt, proof, tactic, line, svars, path):
        self.token, self.ns, self.stmt, self.proof = token, ns, stmt, proof
        self.tactic, self.line, self.svars, self.path = tactic, line, svars, path

    @property
    def full(self):
        if self.token.startswith("_root_."):
            return self.token[len("_root_."):]
        return (self.ns + "." if self.ns else "") + self.token


_SCAN = {}


def scan(path):
    if path in _SCAN:
        return _SCAN[path]
    lines = open(path, encoding="utf-8").read().split("\n")
    stack, recs, k, incom = [], [], 0, False
    while k < len(lines):
        L = lines[k]
        if incom:
            incom = "-/" not in L
            k += 1
            continue
        if L.startswith("/-") and "-/" not in L:
            incom = True
            k += 1
            continue
        m = re.match(r"(namespace|section)\b\s*(\S*)", L)
        if m:
            stack.append({"kind": m.group(1), "name": m.group(2), "vars": []})
            k += 1
            continue
        if re.match(r"end\b", L) and stack:
            stack.pop()
            k += 1
            continue
        if L.startswith("variable"):
            text, j = L[len("variable"):].strip(), k + 1
            while j < len(lines) and lines[j].startswith("  ") and lines[j].strip() and \
                    not lines[j].lstrip().startswith(("--", "theorem", "lemma")):
                text += " " + lines[j].strip()
                j += 1
            try:
                bs, _ = parse_binders(text)
            except ValueError:
                bs = []
            if not stack:
                stack.append({"kind": "top", "name": "", "vars": []})
            fr = stack[-1]["vars"]
            for b in bs:
                fr[:] = [x for x in fr if x[0] != b[0] or b[0] == "_inst"] + [b]
            k = j
            continue
        m = re.match(r"(?:private\s+)?(theorem|lemma)\s+(\S+)", L)
        if not m:
            k += 1
            continue
        token, j, stmt, tail = m.group(2), k, "", None
        acc = L[L.index(token) + len(token):]
        while True:
            depth, p = 0, -1
            for q, ch in enumerate(acc):
                if ch in OPEN:
                    depth += 1
                elif ch in CLOSE:
                    depth -= 1
                elif depth == 0 and acc.startswith(" :=", q) or (depth == 0 and q == 0 and
                                                                   acc.startswith(":=")):
                    p = q
                    break
            if p >= 0:
                stmt, tail = acc[:p], acc[p:].strip()[2:].strip()
                break
            j += 1
            if j >= len(lines) or j - k > 80:
                break
            acc += " " + lines[j].strip()
        if tail is None:
            k += 1
            continue
        proof, tactic = [], False
        if tail == "by":
            tactic = True
        elif tail:
            proof.append("  " + tail)
        j += 1
        while j < len(lines) and (lines[j].startswith(" ") or (
                lines[j] == "" and j + 1 < len(lines) and lines[j + 1].startswith(" "))):
            proof.append(lines[j])
            j += 1
        svars = [b for fr in stack for b in fr["vars"]]
        ns = ".".join(fr["name"] for fr in stack if fr["kind"] == "namespace")
        recs.append(Rec(token, ns, re.sub(r"\s+", " ", stmt).strip(), proof, tactic, k + 1,
                        svars, path))
        k = j
    _SCAN[path] = recs
    return recs


class Thm:
    """A parsed theorem. Two forms: with a constant in front
    `∃ c : ℕ, ∀ {V : Type u} BINDERS, HYPS → CONCL` (the pack carries the constant: `self.const`)
    and plain `[BINDERS] : [∀ BINDERS,] HYPS → CONCL` with the binders of `variable` lines that
    the statement mentions (no constant: `self.const` is False)."""

    def __init__(self, rec):
        self.rec = rec
        self.name, self.proof, self.tactic, self.path = rec.token, rec.proof, rec.tactic, rec.path
        name = rec.token
        sig, rest = parse_binders(rec.stmt)
        if not rest.startswith(": "):
            raise ValueError(f"{name}: no `:` after the binders")
        typ = rest[2:].strip()
        self.cname = None
        m = re.match(r"∃ (c[\w'₀-₉]*) : ℕ, (.*)$", typ)
        if m:
            self.cname, typ = m.group(1), m.group(2)
        self.const = self.cname is not None
        fa = []
        while typ.startswith("∀ "):
            b, typ = parse_forall(typ)
            fa += b
        # binders: the `variable` ones that are mentioned, the signature, the ∀
        mine = sig + fa
        body_text = " ".join([b[1] for b in mine] + [typ])
        used = set()
        grew = True
        sv = [b for b in rec.svars if b[0] != "_inst" and b[0] not in [x[0] for x in mine]]
        while grew:
            grew = False
            for (n, t, br) in sv:
                if n in used or n == "_":
                    continue
                bound = re.search(r"[∀∃] [^,]*(?<![\w'.])" + re.escape(n) + r"(?![\w'])[^,]*,", body_text)
                if (has_word(n, body_text) and not bound) or any(has_word(n, t2) for (n2, t2, _) in sv
                                                  if n2 in used):
                    used.add(n)
                    grew = True
        inc = [b for b in sv if b[0] in used]
        allb = inc + mine
        if self.const and (inc or sig):
            raise ValueError(f"{name}: a constant in front together with signature binders")
        vb = [b for b in allb if b[0] == "V" and b[1].startswith("Type")]
        self.vbr = vb[0][2] if vb else None
        self.vtype = vb[0][1] if vb else None
        self.binders = [b for b in allb if not (b[0] == "V" and b[1].startswith("Type"))]
        self.universes = "u,v" if any("Type v" in b[1] for b in allb) else ("u" if self.vbr else "")
        parts = split_top(typ, "→")
        self.hyps, concl = parts[:-1], parts[-1]
        concl = concl.strip()
        if concl.startswith("(") and concl[match_paren(concl, 0) + 1:].startswith(".Derivable "):
            j = match_paren(concl, 0)
            self.kind, self.subject = "law", concl[1:j]
            self.bounds = concl[j + 1 + len(".Derivable "):]
        else:
            args = split_top(concl, " ")
            if args and args[0].replace("PTK.", "") in ("DerivesEach", "Derives") and len(args) == 5:
                self.kind = "each" if args[0].endswith("DerivesEach") else "one"
                self.subject, self.args = args[4], args[1:]
            else:
                raise ValueError(f"{name}: conclusion not recognised: {concl[:80]}")
        # data: binders that occur in the subject (plain: also in the subjects of the premises)
        extra = ""
        if not self.const:
            for h in self.hyps + [b[1] for b in self.binders]:
                if judg_kind(h):
                    sp = split_top(h, " ")
                    extra += " " + sp[-1] + (" " + sp[1] if len(sp) == 5 and not re.fullmatch(r"[\w']+", sp[1]) else "")
        names = {n for (n, t, b) in self.binders
                 if b != "[" and n != "_" and (has_word(n, self.subject) or has_word(n, extra))}
        grew = True
        while grew:
            grew = False
            for (n, t, b) in self.binders:
                if b != "[" and n != "_" and n not in names and any(
                        has_word(n, t2) for (n2, t2, _) in self.binders if n2 in names):
                    names.add(n)
                    grew = True
        self.data = [(n, t) for (n, t, b) in self.binders if n in names]
        # premises: judgements (arrow hypotheses or named binders), also under `∀ x ∈ l,` and
        # `p →` (genpack2, U3 part S: a realizer `πᵢ : _ → … → Derivation V` of the family);
        # entries (source 'h'|'b', index, realizer name, its type, name of the hypothesis, spine)
        self.prem = []
        sub = "₁₂₃₄₅₆₇₈₉"

        def pname():
            return "π" + (sub[len(self.prem)] if len(self.prem) < 9 else str(len(self.prem)))

        def prem_of(h):
            jk = judg_kind(h)
            if jk and first_top(h.strip(), "→") < 0:
                return jk, []
            r = judg_tail(h)
            return (r[0], r[1]) if r else None

        def rty(kind, spine):
            tys = [self.var_type(x, spine) for x in spine if x[0] == "var"]
            return "".join(t + " → " for t in tys) + \
                ("List (Derivation V)" if kind == "each" else "Derivation V")
        for k, h in enumerate(self.hyps):
            pr = prem_of(h)
            if pr:
                self.prem.append(("h", k, pname(), rty(*pr), f"h{k + 1}", pr[1]))
        for k, (n, t, b) in enumerate(self.binders):
            pr = prem_of(t) if b != "[" else None
            if pr:
                self.prem.append(("b", k, pname(), rty(*pr), n, pr[1]))
        self.vres = "V" if self.vbr else "_"
        self.res = ("Derivation " if self.kind == "one" else "List (Derivation ") + self.vres + \
            ("" if self.kind == "one" else ")")
        if not self.vbr and self.kind == "law":
            # genpack2: a law over a concrete type of variables (`ArithVar 2 B`): the type of the
            # derivations is read off the law (`lawVarOf` of `L2Scratch/LawVar.lean`)
            self.res = f"List (Derivation (lawVarOf ({self.subject})))"
        # names
        full = rec.full
        m = re.match(r"(.*?)\.?(Derives|DerivesEach|Law\.Derivable)\.(\w+)$", full)
        self.tool = bool(m)
        if m and m.group(2) != "Law.Derivable":
            pre, jud, tail = m.group(1), m.group(2), m.group(3)
            pre = pre + "." if pre else ""
            self.base = "_root_." + pre + tail + ("_each" if jud == "DerivesEach" else "")
            self.real = "_root_." + pre + ("RealizesEach." if jud == "DerivesEach" else "Realizes.") + tail
        elif m:
            pre, tail = m.group(1), m.group(3)
            pre = pre + "." if pre else ""
            self.base = "_root_." + pre + tail + "_law"
            self.real = "_root_." + pre + "Law.Realized." + tail
        else:
            base = re.sub(r"_(derivable|derivesEach|derives)$", "", name)
            if base == name:
                warn(f"{name}: name without the suffix _derivable / _derivesEach / _derives")
            self.base = base
            self.real = base + {"law": "_realized", "each": "_realizesEach", "one": "_realizes"}[
                self.kind]
        self.libname = full
        self.callees = re.findall(r":= ([\w'.]+?)\.\{u\}", "\n".join(self.proof))
        self.params = None
        self.optimistic = self._optimistic()

    def _optimistic(self):
        """A statement whose realizer form is a guess: a premise that is a family or an
        implication of judgements, a case distinction, a membership proof."""
        txt = " ".join(self.hyps + [b[1] for b in self.binders if b[0] != "_inst"])
        plain_prem = {p[4] for p in self.prem}
        for k, h in enumerate(self.hyps):
            if k not in [p[1] for p in self.prem if p[0] == "h"] and re.search(r"Derives", h):
                return True
        for (n, t, b) in self.binders:
            if n not in plain_prem and re.search(r"Derives", t):
                return True
        return bool(re.search(r"by_cases|of_subset", self.name))

    # ---- pieces of text -------------------------------------------------------------------
    def all_data(self):
        return self.data + [(p[2], p[3]) for p in self.prem]

    def dnames(self):
        return " ".join(n for n, _ in self.all_data())

    def gargs(self):
        """arguments of the generator after its name (V, the data, the realizers)"""
        return " ".join((["V"] if self.vbr else []) + [n for n, _ in self.all_data()])

    def items(self):
        """the binders in order, V first, the realizers after the leading implicit binders"""
        pre = [("V", self.vtype, self.vbr)] if self.vbr else []
        lead = 0
        while lead < len(self.binders) and self.binders[lead][2] == "{":
            lead += 1
        if self.vbr == "(":
            lead = 0
        prem = [(p[2], p[3], "{") for p in self.prem]
        bs = []
        for k, (n, t, b) in enumerate(self.binders):
            for p in self.prem:
                if p[0] == "b" and p[1] == k:
                    t = realize_premise(t, p[2])[0]
            bs.append((n, t, b))
        inst = [("_inst", "DecidableEq V", "[")] if self.need_inst() else []
        return pre + bs[:lead] + prem + inst + bs[lead:]

    def var_type(self, x, spine):
        """The type of a variable bound in the prefix of a premise (a family of judgements), read
        off the text: `ℕ` under `<`/`≤`, the element type of a list binder under `∈`; a bare
        `∀ j,` is typed by a following `j < …`; else ℕ (a guess; Lean checks it)."""
        _, n, rel, bound = x
        if rel in ("<", "≤", ">", "≥"):
            return "ℕ"
        if rel == "∈":
            b = bound.strip()
            for (bn, bt, bb) in self.binders:
                if bn == b:
                    m = re.fullmatch(r"(?:List|Finset|Set|Multiset) (.+)", bt.strip())
                    if m:
                        return "(" + m.group(1) + ")" if " " in m.group(1) and not \
                            m.group(1).startswith("(") else m.group(1)
            if b.endswith(".vars"):
                return "V"
            if re.match(r"(List|Finset)\.range", b):
                return "ℕ"
            return "ℕ"
        for y in spine:
            if y[0] == "cond" and re.match(re.escape(n) + r" [<≤] ", y[1]):
                return "ℕ"
        return "ℕ"

    def need_inst(self):
        """`[DecidableEq V]` on every pack (decision of U3, part B): unless the statement has it"""
        return bool(self.vbr) and not any(b == "[" and re.fullmatch(r"DecidableEq V", t)
                                          for (n, t, b) in self.binders)

    def binder_text(self):
        groups, last = [], None
        for (n, t, b) in self.items():
            if last and last[1] == t and last[2] == b and b != "[" and "_ →" not in t:
                last[0].append(n)
            else:
                last = ([n], t, b)
                groups.append(last)
        out = []
        for (ns, t, b) in groups:
            if b == "[":
                out.append(f"[{t}]")
            else:
                out.append(f"{b}{' '.join(ns)} : {t}{')' if b == '(' else '}'}")
        return " ".join(out)

    def hyp_text(self):
        hs = list(self.hyps)
        for p in self.prem:
            if p[0] == "h":
                hs[p[1]] = realize_premise(hs[p[1]], p[2])[0]
        return hs

    def concl_text(self, gen):
        if self.kind == "law":
            return f"({self.subject}).Realized ({gen}) {self.bounds}"
        head = "RealizesEach" if self.kind == "each" else "Realizes"
        return f"{head} ({gen}) " + " ".join(self.args)

    def statement(self, gen, indent):
        """`[∃ c : ℕ, ] ∀ binders, hyps → concl` wrapped, first line at `indent`."""
        pre = f"∃ {self.cname} : ℕ, " if self.const else ""
        bt = self.binder_text()
        out = [fill(pre + ("∀ " + bt + "," if bt else "").rstrip(), indent)] if (pre or bt) else []
        hs = self.hyp_text()
        if hs:
            out.append(fill_items([h + " →" for h in hs], indent + 2))
        out.append(fill(self.concl_text(gen + (" " + self.gargs() if self.gargs() else "")), indent + 4))
        return "\n".join(out)

    def explicit_args(self):
        """names of the explicit binders and of the arrow hypotheses, in order"""
        out = [n for (n, t, b) in self.items() if b == "(" and n != "_"]
        out += [f"h{k + 1}" for k in range(len(self.hyps))]
        return out


def extract(path, name):
    for r in scan(path):
        if r.token == name:
            return Thm(r)
    return None
PARAM = {"τ": ("(τ : TautFam)", "{τ : TautFam}", "∀ q, IsTautGen (τ q)", "hτ", "exists_tautFam"),
         "κ": ("(κ : CarryFam.{u})", "{κ : CarryFam.{u}}", "IsCarryRecGen κ", "hκ",
               "exists_isCarryRecGen.{u}")}
# parameters of the theorems that the pilot ported by hand
KNOWN = {"carryRec_derivesEach": ["κ"], "uaddCongrLaw_derivable": ["τ", "κ"],
         "uaddCongr_derivesEach": ["τ", "κ"]}
# genpack2: the name of the generator of a hand-ported pack when it is not `BASE.gen`
GENNAME = {"carryRecLaw": "carryRecGen"}
TAUT = re.compile(r"step_of_abstract|derivable_of_abstract|derivable_of_valid|Derives\.of_valid")
CALLEE = re.compile(r"(?<![\w.'])([\w']+_(?:derivable|derivesEach|derives))(?![\w'])")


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

    def plain_callees(self, t):
        txt = "\n".join(x for x, c in zip(t.proof, self.comment_flags(t.proof)) if not c)
        return [c for c in dict.fromkeys(CALLEE.findall(txt)) if c != t.name]

    def params(self, name):
        if name in KNOWN:
            return KNOWN[name]
        t = self.find(name)
        if t is None:
            return []
        if t.params is None:
            t.params = []  # recursion guard
            ps = set()
            if TAUT.search("\n".join(t.proof)):
                ps.add("τ")
            for c in t.callees + self.plain_callees(t):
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
            if not t.const or True:
                # genpack2 (plain callees): a called theorem with parameters gets them first
                def pc(m):
                    c = m.group(1)
                    ps = self.params(c)
                    return " ".join([c] + [PARAM[p][3] for p in ps]) if ps else c
                new = CALLEE.sub(pc, new)
            new = new.replace("Law.Derivable.", "Law.Realized.")
            new = re.sub(r"\bLaw\.step_of_abstract(?![\w'.])", "Law.realizes_step_of_abstract (hτ _)", new)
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
                try:
                    wrapped = fill(new.strip(), ind, ind if new.strip()[0].isupper() or
                                   new.lstrip().startswith(("$", "\\")) else ind + 2)
                except ValueError:
                    # genpack2: a line whose brackets continue on the next line: break at spaces
                    parts, cur = [], ""
                    for w in new.strip().split(" "):
                        if cur and ind + len(cur) + 1 + len(w) > WIDTH:
                            parts.append(" " * (ind if not parts else ind + 2) + cur)
                            cur = w
                        else:
                            cur = (cur + " " + w) if cur else w
                    parts.append(" " * (ind if not parts else ind + 2) + cur)
                    wrapped = "\n".join(parts)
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
    def emit(self, name, hole=None, recover=True):
        """The four declarations of `name`. `hole`: None (the pack is the proof of the library
        after renaming) or the list of the lines of a hint (the pack is `:= by` `sorry`, with
        `-- HINT:` / `-- TEMPLATE:` lines above it, the format of `exp/fill.py`)."""
        t = self.find(name)
        if t is None:
            raise SystemExit(f"genpack: {name} not found or not of the supported form")
        ps = self.params(name)
        # a statement without `V` (a law over a concrete type) lives in universe 0
        uni = (lambda x: x) if t.vbr else (lambda x: x.replace(".{u}", ".{0}"))
        pexp = " ".join(uni(PARAM[p][0]) for p in ps)
        pimp = " ".join(uni(PARAM[p][1]) for p in ps)
        pargs = "".join(" " + p for p in ps)
        phyps = [PARAM[p][2] for p in ps]
        hnames = [PARAM[p][3] for p in ps]
        data = t.all_data()
        dnames = t.dnames()
        inst = t.need_inst()
        rho_items = (["(V : Type u) →"] if t.vbr else []) + \
            (["[DecidableEq V] →"] if inst else []) + [
            (f"({n} : {ty}) →" if any(has_word(n, ty2) for _, ty2 in data) or
             (not t.vbr and t.kind == "law")
             else (f"({ty}) →" if len(split_top(ty, "→")) > 1 else ty + " →"))
            for n, ty in data] + [t.res + " //"]
        if hole is not None:
            proof, touched = [], 0
        else:
            proof, touched = self.port_proof(t)
            # genpack2 (U3 part S): `fun {V …} x` of the library proof: the realizers and the
            # instance of the statement are implicit binders in front of the explicit ones
            extra = len(t.prem) + (1 if inst else 0)
            if extra and t.vbr == "(":
                for i, x in enumerate(proof):
                    if re.search(r"fun V ", x):
                        proof[i] = re.sub(r"fun V ", "fun V " + "_ " * extra, x, count=1)
                        break
            elif extra and any("fun {V" in x for x in proof):
                done = False
                for i, x in enumerate(proof):
                    if not done and re.search(r"fun \{V[^}]*\} ", x):
                        proof[i] = re.sub(r"fun (\{V[^}]*\} (?:\{[^}]*\} )*)",
                                          lambda m: "fun " + m.group(1) + "_ " * extra,
                                          x, count=1)
                        done = True
        lib = t.path.split("TC0SubExp/")[-1]
        o = []
        if hole is not None:
            o += ["-- " + h if not h.startswith("--") else h for h in hole]
        o.append(fill(f"/-- `{name}` (`{lib}`) with the derivations named: a pack "
                      + ("with a constant in front" if t.const else "without a constant")
                      + (". A hole (`sorry`): to be proved by porting the proof of the library. -/"
                         if hole is not None else
                         ". The proof is the proof of the library after renaming. -/"), 0, 0))
        o.append(fill(f"def {t.base}.pack {pexp} :".replace("  ", " "), 0, 4))
        rho = "ρ'" if any(n == "ρ" for (n, _, _) in t.binders) else "ρ"
        o.append("    {" + rho + " : " + fill_items(rho_items, 9).lstrip())
        if phyps:
            o.append(fill(" ".join(("(" + h + ")" if h.startswith("∀") else h) + " →" for h in phyps), 6))
        stm = t.statement(rho, 6)
        end = " := by" if hole is not None else " :="
        o.append(stm + ("\n    }" + end if len(stm.split("\n")[-1]) + 4 > WIDTH else "}" + end))
        if hole is not None:
            o.append("  sorry")
        elif t.const:
            lam = f"fun {' '.join(hnames)} => " if hnames else ""
            if t.tactic:
                o.append(f"  ⟨_, {lam}by")
            else:
                o.append(f"  ⟨_, {lam.rstrip()}" if lam else "  ⟨_,")
            o.append("\n".join(proof) + "⟩")
        else:
            names = [n if b != "[" else "_" for (n, ty, b) in t.items()]
            intro = "intro " + " ".join(names)
            o.append(f"  ⟨_, {'fun ' + ' '.join(hnames) + ' => ' if hnames else ''}by")
            o.append("    " + intro)
            if t.tactic:
                o.append("\n".join(proof) + "⟩")
            else:
                o.append("    exact (" + proof[0].strip())
                o.append("\n".join(proof[1:]) + ")⟩")
        o.append("")
        o.append(f"/-- The generator of `{t.base}.pack`. -/")
        groups = []
        for n, ty in data:
            if groups and groups[-1][1] == ty and "_ →" not in ty:
                groups[-1][0].append(n)
            else:
                groups.append(([n], ty))
        dbind = " ".join(f"({' '.join(ns)} : {ty})" for ns, ty in groups)
        gen = GENNAME.get(t.base, t.base + ".gen")
        head = f"def {t.base}.gen {pexp}" + (" (V : Type u)" if t.vbr else "") + \
            (" [DecidableEq V]" if inst else "") + (" " + dbind if dbind else "") + " :"
        head = head.replace("  ", " ")
        if len(head) + len(t.res) + 4 <= WIDTH:
            o.append(f"{head} {t.res} :=")
        else:
            o.append(fill(head, 0, 4) + f"\n    {t.res} :=")
        o.append(f"  ({t.base}.pack{pargs}).1" + (" " + t.gargs() if t.gargs() else ""))
        o.append("")
        o.append(f"/-- `{name}` with the generator named. -/")
        esc = name.replace("_", "\\_")
        slug = re.sub(r"[^a-z0-9]+", "-", t.base.lower()).strip("-")
        o.append(f'@[blueprint "uni:{slug}-realized"')
        o.append(prose(f"(statement := /-- The statement `{esc}` of the library with its "
                       "derivations named: the generator of this pack, a function of the data of the "
                       "statement and not of its bounds, realizes it, relative to the generators "
                       "that are its parameters. -/)]"))
        hb = " ".join(f"({PARAM[p][3]} : {PARAM[p][2]})" for p in ps)
        o.append(fill(f"theorem {t.real} {pimp} {hb} :".replace("  ", " "), 0, 4))
        o.append(t.statement(f"{t.base}.gen{pargs}", 4) + " :=")
        o.append(f"  ({t.base}.pack{pargs}).2" + "".join(" " + h for h in hnames))
        o.append("")
        if not recover:
            o.append(f"-- NOTE: no recovered statement of `{name}` (the proof from the pack does not compile)")
            flags = self.comment_flags(t.proof)
            return "\n".join(o)
        o.append(f"/-- The statement of the library, `{name}`, from the pack. -/")
        o.append(f"theorem {t.base}' : type_of% @{t.libname}"
                 + (f".{{{t.universes}}}" if t.universes else "") + " := by")
        if inst:
            o.append("  classical")
        for p in ps:
            o.append(f"  obtain ⟨_, {PARAM[p][3]}⟩ := {uni(PARAM[p][4])}")
        if t.const:
            o.append(f"  obtain ⟨c, hc⟩ := {t.real}" + "".join(" " + h for h in hnames))
        hcname = "hc" if t.const else f"({t.real}" + "".join(" " + h for h in hnames) + ")"
        if t.const:
            o.append("  refine ⟨c, ?_⟩")
        # genpack2: every binder of the library statement is introduced by name, in its order
        lb2 = (["V"] if t.vbr else []) + [n if b != "[" else "_" for (n, ty, b) in t.binders]
        lb2 += [f"h{k + 1}" for k in range(len(t.hyps))]
        o.append("  intro " + " ".join(lb2) if lb2 else "  skip")
        call = []
        for (n, ty, b) in [("V", "", t.vbr)] * bool(t.vbr) + t.binders:
            if b == "(" and n != "_":
                call.append(n)
        call += [f"h{k + 1}" for k in range(len(t.hyps))]
        for p in t.prem:
            ex = "exists_realizesEach" if "List" in p[3] else "exists_realizes"
            if p[5]:
                us = [f"u{i + 1}" for i in range(len(p[5]))]
                o.append(f"  choose! {p[2]}' {p[4]}' using fun {' '.join(us)} => "
                         f"({p[4]} {' '.join(us)}).{ex}")
            else:
                o.append(f"  obtain ⟨_, {p[4]}'⟩ := {p[4]}.{ex}")
            call = [c if c != p[4] else p[4] + "'" for c in call]
        back = {"law": "derivable", "each": "derivesEach", "one": "derives"}[t.kind]
        cexpr = f"({hcname} {' '.join(call)}).{back}"
        o.append(fill("exact " + cexpr, 2, 4))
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
    def cert(self, name, stub=None):
        t = self.find(name)
        ps = self.params(name)
        pexp = " ".join(PARAM[p][0].replace(".{u}", ".{0}") for p in ps)
        pargs = "".join(" " + p for p in ps)
        data = t.all_data()
        binds, hyps, app = [], [], []
        dnamesset = [n for n, _ in data]
        bv = "ξ" if "x" in dnamesset else "x"
        for n, ty in data:
            tyW = sub_word("V", "U", ty)
            # genpack2: the datum closure: a type that mentions another datum (`x : Interface V B`)
            # is a dependent function type `(ξ : α) → Interface U (B ξ)`
            dep = [m for m in dnamesset if m != n and has_word(m, tyW)]
            if dep:
                tyD = tyW
                for m in dep:
                    tyD = sub_word(m, f"({m} ξ)", tyD)
                binds.append((n, f"(ξ : α) → {tyD}"))
            else:
                binds.append((n, f"α → {tyW}"))
            if ty == "BitSeq V":
                hyps.append(f"(h{n} : PolyTime fun p : α × ℕ => {n} p.1 p.2)")
            elif ty.startswith("Interface V "):
                # genpack2 (from part N): the sign and the magnitudes of an interface
                hyps.append(f"(h{n} : PolyTime fun ξ => ({n} ξ).sign)")
                hyps.append(f"(h{n}' : PolyTime fun ξ => ({n} ξ).mags)")
            else:
                hyps.append(f"(h{n} : PolyTime {n})")
            app.append(f"({n} {bv})")
        text = "\n".join(t.proof)
        seen, k = [], 0
        if stub:
            text = ""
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
                GENNAME.get(c.base, f"{c.base}.gen") + "".join(" " + p for p in cps)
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
            if groups and groups[-1][1] == ty and "ξ" not in ty:
                groups[-1][0].append(n)
            else:
                groups.append(([n], ty))
        bind = " ".join("{" + " ".join(ns) + " : " + ty + "}" for ns, ty in groups)
        o = []
        if stub:
            o.append("-- STUB" + (" optimistic" if stub == "optimistic" else "") + f" {name}")
        o += [f"/-- Certificate of `{t.base}.gen`: polynomial time in every model for the law tools,",
              "relative to certificates of the called generators on the operands. -/"]
        esc = name.replace("_", "\\_")
        slug = re.sub(r"[^a-z0-9]+", "-", t.base.lower()).strip("-")
        o.append(f'@[blueprint "uni:{slug}-gen-poly-time"')
        o.append(prose(f"(statement := /-- The generator of `{esc}` is polynomial-time, in every "
                       "model of polynomial-time computation for the law tools, if the bits of its "
                       "operands are polynomial-time functions of the input and of the position (in "
                       "unary) and the generators that it calls are polynomial-time on the operands "
                       "that occur. -/)]"))
        o.append(fill(f"theorem {t.base}.gen_polyTime {pexp} {bind} {' '.join(hyps)} :"
                      .replace("  ", " "), 0, 4))
        gen = GENNAME.get(t.base, t.base + ".gen")
        o.append(fill(f"PolyTime (fun {bv} => {gen}{pargs} U {' '.join(app)}) :="
                      + (" sorry" if stub else " by"), 4))
        if not stub:
            o.append(f"  bitseq_cert [{gen}, {t.base}.pack]")
        return "\n".join(o)


# ---- certificates: statements for every kind of datum (U3 part CS) ------------------------------
# The hypotheses of a certificate, by the type of the datum (`V` is written `U` in a certificate;
# `α` is the type of the input, the bound variable of the conclusion is `ξ`):
#   ℕ, Bool, Formula, Sequent, Derivation, lists and products of these: `PolyTime d`;
#   a bit sequence `X : BitSeq V` (`ℕ → Formula V`): `PolyTime fun p : α × ℕ => X p.1 p.2`
#     (the index in unary);
#   a family `D₁ → … → Dₖ → T` with codes `Dᵢ`: `PolyTime fun p : α × D₁ × … × Dₖ => F p.1 …`
#     (one more `ℕ` when `T` is a bit sequence), also for families of derivations;
#   a list `Xs` of bit sequences: its rows, `PolyTime fun p : α × ℕ => (Xs p.1).map fun X => X p.2`
#     (the length is the length of a row, so nothing else is needed);
#   `x : Interface V B`: `PolyTime fun ξ => (x ξ).sign` and `… (x ξ).mags`, the width `B` being
#     a datum: `x : (ξ : α) → Interface U (B ξ)`;
#   `xs : Fin m → Interface V B`: the lists of signs and of magnitudes,
#     `PolyTime fun ξ => List.ofFn fun i => (xs ξ i).sign` (and `.mags`);
#   `p : Prop` with `[Decidable p]`: `p : α → Prop`, `[∀ ξ, Decidable (p ξ)]` and
#     `PolyTime fun ξ => decide (p ξ)`;
#   a proof (`B ≤ B'`): `∀ ξ, B ξ ≤ B' ξ`, no hypothesis;
#   anything else (a function on bit sequences, `Fin n`-typed data, `∀ z : Prop`): no statement.
CODE_ATOM = re.compile(r"^(ℕ|Bool|Unit|V|Formula V|Sequent V|Derivation V)$")


def is_code_type(ty):
    ty = ty.strip()
    if ty.startswith("(") and match_paren(ty, 0) == len(ty) - 1:
        return is_code_type(ty[1:-1])
    if CODE_ATOM.match(ty):
        return True
    parts = split_top(ty, "×")
    if len(parts) > 1:
        return all(is_code_type(p) for p in parts)
    if ty.startswith("List "):
        return is_code_type(ty[5:])
    return False


def is_bitseq_type(ty):
    return ty.strip() in ("BitSeq V", "ℕ → Formula V")


def classify(ty):
    """The kind of a datum of type `ty` (written with `V`): a pair (kind, info)."""
    ty = ty.strip()
    if is_bitseq_type(ty):
        return "fam", ([], "BitSeq V")
    if ty.startswith("Interface V "):
        return "iface", None
    if ty in ("List (BitSeq V)", "List (ℕ → Formula V)"):
        return "bsl", None
    if re.match(r"^Fin (\(.*\)|[\w']+) → Interface V .*$", ty):
        return "ifam", None
    if ty == "Prop":
        return "prop", None
    if re.search(r"≤|<|=|∈|≠", ty) and "→" not in ty:
        return "proof", None
    if is_code_type(ty):
        return "code", None
    arrows = split_top(ty, "→")
    if len(arrows) > 1 and not ty.startswith("("):
        doms, cod = arrows[:-1], arrows[-1].strip()
        if all(is_code_type(d) for d in doms) and (is_code_type(cod) or is_bitseq_type(cod)):
            return "fam", (doms, cod)
    return "none", None


def tuple_proj(i, n, b="p"):
    """The `i`th component (0 = first) of `α × D₁ × … × Dₙ` as a chain of projections of `b`."""
    return f"{b}.1" if i == 0 else b + ".2" * i + (".1" if i < n else "")


def cert_parts(data, insts=()):
    """The statement of a certificate from the data `[(name, type)]` of a generator (types written
    with `V`) and the types of its instance binders. Returns (binds, hyps, app, reason): `binds`
    the binders `[(name, type)]` (and `("[]", type)` for an instance), `hyps` the hypotheses,
    `app` the arguments of the generator at `ξ`; `reason` is not None when no statement can be
    written."""
    names = [n for n, _ in data]
    ren = {n: n + "₀" for n in names if n in ("U", "α", "ξ")}
    nm = lambda n: ren.get(n, n)
    b = next(c for c in ("p", "ζ", "θ", "ω") if c not in [nm(n) for n in names])
    dec = {m.group(1) for t in insts for m in [re.match(r"Decidable ([\w']+)$", t.strip())] if m}
    kinds = {n: classify(ty) for n, ty in data}
    binds, hyps, app = [], [], []
    for n, ty in data:
        kind, info = kinds[n]
        if kind == "none":
            return None, None, None, f"no code for the datum `{n} : {ty}`"
        if kind == "prop" and n not in dec:
            return None, None, None, f"the proposition `{n}` has no `Decidable` instance"
        tyU = sub_word("V", "U", ty)
        dep = [m for m in names if m != n and m != "V" and has_word(m, ty)]
        tyD = tyU
        for m in dep:
            tyD = sub_word(m, f"({nm(m)} ξ)", tyD)
        if kind == "prop":
            binds.append((nm(n), "α → Prop"))
            binds.append(("[]", f"∀ ξ : α, Decidable ({nm(n)} ξ)"))
        elif kind == "proof":
            binds.append((nm(n), f"∀ ξ : α, {tyD}"))
        elif dep:
            binds.append((nm(n), f"(ξ : α) → {tyD}"))
        else:
            binds.append((nm(n), f"α → {tyU}"))
        h = "h" + nm(n)
        if kind == "code":
            hyps.append(f"({h} : PolyTime {nm(n)})")
        elif kind == "fam":
            doms, cod = info
            comps = ["α"] + [sub_word("V", "U", d) for d in doms] + \
                (["ℕ"] if is_bitseq_type(cod) else [])
            k = len(comps) - 1
            args = " ".join(tuple_proj(i, k, b) for i in range(1, k + 1))
            hyps.append(f"({h} : PolyTime fun {b} : {' × '.join(comps)} => "
                        f"{nm(n)} {tuple_proj(0, k, b)} {args})")
        elif kind == "iface":
            hyps.append(f"({h}_sign : PolyTime fun ξ => ({nm(n)} ξ).sign)")
            hyps.append(f"({h}_mags : PolyTime fun ξ => ({nm(n)} ξ).mags)")
        elif kind == "bsl":
            hyps.append(f"({h} : PolyTime fun {b} : α × ℕ => ({nm(n)} {tuple_proj(0, 1, b)}).map "
                        f"fun X => X {tuple_proj(1, 1, b)})")
        elif kind == "ifam":
            hyps.append(f"({h}_sign : PolyTime fun ξ => List.ofFn fun i => ({nm(n)} ξ i).sign)")
            hyps.append(f"({h}_mags : PolyTime fun ξ => List.ofFn fun i => ({nm(n)} ξ i).mags)")
        elif kind == "prop":
            hyps.append(f"({h} : PolyTime fun ξ => decide ({nm(n)} ξ))")
        app.append(f"({nm(n)} ξ)")
    return binds, hyps, app, None


def group_binds(binds):
    """Binder groups `{x y : α → T}` (a type that mentions `ξ` is not shared); an instance
    `[∀ ξ, Decidable (p ξ)]`."""
    groups = []
    for n, ty in binds:
        if n != "[]" and groups and groups[-1][1] == ty and "ξ" not in ty and groups[-1][0][0] != "[]":
            groups[-1][0].append(n)
        else:
            groups.append(([n], ty))
    return ["[" + ty + "]" if ns[0] == "[]" else "{" + " ".join(ns) + " : " + ty + "}"
            for ns, ty in groups]


def gen_header(header):
    """Parse the text between the name of a `def X.gen` and its `:=`: the binders and the result
    type."""
    bs, rest = parse_binders(" ".join(header.split()).strip())
    if not rest.startswith(":"):
        raise ValueError("no result type")
    return bs, rest[1:].strip()


def twin_cert(name, header, extra_unfold=(), prims=(), hole=None, kappa_closed=True,
              has_pack=True, pow2=False, hq=False, tactic="bitseq_cert2"):
    """The certificate of the generator `name` (`….gen`) of a twin, from the header of its `def`.
    Returns (text, reason): `text` is None (and `reason` set) when no statement can be written.
    `hole`: None (proved by `bitseq_cert`) or the hint lines of a hole (`:= by` `sorry`)."""
    bs, result = gen_header(header)
    base = name[:-4]
    short = re.sub(r"^(_root_\.)?(TC0SubExp\.)?(PTK\.)?", "", base)
    vb = [x for x in bs if x[0] == "V" and x[1].startswith("Type")]
    if not vb:
        return None, "the type of the result depends on the datum (a law over `Fin b`)"
    implicit_v = vb[0][2] == "{"
    params = {x[0] for x in bs if x[0] in ("τ", "κ")}
    data = [(n, ty) for (n, ty, br) in bs if br == "(" and n not in ("τ", "κ", "V")]
    insts = [ty for (n, ty, br) in bs if br == "["]
    for (n, ty, br) in bs:
        if br in "{" and n not in ("V",):
            return None, f"an implicit datum `{{{n} : {ty}}}`"
    binds, hyps, app, reason = cert_parts(data, insts)
    if reason:
        return None, reason
    if pow2:
        # U3 part CS2: a number datum fed to a block operation (`usumB`, `umulB`, `wblock`,
        # `wlist`) needs `PolyTime fun ξ => 2 ^ b ξ` (`u3/Ob.md`, `u3/Oc.md`)
        for n, ty in data:
            if n in ("b", "b'") and ty.strip() == "ℕ":
                hyps.append(f"(hpow_{n.replace(chr(39), 'p')} : PolyTime fun ξ => 2 ^ {n} ξ)")
    if hq:
        # a modulus datum is positive (`u3/Md.md`: residues are polynomial only for `q ≥ 1`)
        for n, ty in data:
            if n == "q" and ty.strip() == "ℕ":
                hyps.append("(hq1 : ∀ ξ, 1 ≤ q ξ)")
            elif n in ("qs", "qs'", "qs₁", "L") and ty.strip() == "List ℕ":
                hyps.append(f"(hq1_{n.replace(chr(39), 'p')} : ∀ ξ, ∀ q ∈ {n} ξ, 1 ≤ q)")
    pexp = " ".join(PARAM[p][0].replace(".{u}", ".{0}") for p in ("τ", "κ")
                    if p in params and not (p == "κ" and kappa_closed))
    kap = ""
    if "κ" in params and kappa_closed:
        kap = "(carryRecGen τ)" if "τ" in params else "carryRecClosed"
    gargs = " ".join(x for x in ["τ" if "τ" in params else "", kap] if x)
    app_all = " ".join(x for x in [gargs, "(V := U)" if implicit_v else "U", *app] if x)
    if hole is None:
        # the hypotheses are used by `fun_prop` through the context: `_h` silences the linter
        hyps = ["(_h" + h[2:] for h in hyps]
    bind = " ".join(group_binds(binds))
    if prims:
        bind = " ".join(prims) + " " + bind
    esc = short.replace("_", "\\_")
    slug = re.sub(r"[^a-z0-9]+", "-", short.lower()).strip("-")
    o = []
    if hole is not None:
        for h in hole:
            h = h if h.startswith("--") else "-- " + h
            if len(h) > WIDTH and h.startswith("-- HINT"):
                h = textwrap.fill(h, width=WIDTH, subsequent_indent="-- ", break_long_words=False,
                                  break_on_hyphens=False)
            o.append(h)
    o.append(prose(f"/-- Certificate of `{short}.gen`: polynomial time in the model of the context, as a "
                  "function of its data (one hypothesis per argument, no hypothesis about another "
                  "generator"
                  + (", the carry generator at `carryRecGen τ`" if kap else "") + "). -/", 0, 0))
    o.append(f'@[fun_prop, blueprint "uni:{slug}-gen-poly-time"')
    o.append(prose(f"(statement := /-- The generator of `{esc}` is polynomial-time, in every "
                   "model of polynomial-time computation for the law tools, as a function of its "
                   "data: the bits of the bit sequences are polynomial-time functions of the "
                   "input and of the position (in unary). -/)]"))
    o.append(fill(f"theorem {base}.gen_polyTime {pexp} {bind} {' '.join(hyps)} :".replace("  ", " "),
                  0, 4))
    o.append(fill(f"PolyTime (fun ξ => {name} {app_all}) :=" + (" by"), 4))
    if hole is not None:
        o.append("  sorry")
    else:
        unf = ", ".join([name] + ([base + ".pack"] if has_pack else []) + list(extra_unfold))
        line = f"  {tactic} [{unf}]"
        if len(line) > WIDTH:
            line = f"  {tactic} [" + ",\n    ".join(unf.split(", ")) + "]"
        o.append(line)
    return "\n".join(o), None


def twin_gens(text):
    """The generators of a twin, in order: [(name, header, line)]; the definitions of the same
    base that the generator needs unfolded (`X.inst`, `X.abs`, …) are listed as helpers."""
    out, helpers = [], {}
    for m in re.finditer(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:noncomputable )?def ([\w'.₀-₉]+)"
                         r"((?:.|\n)*?):=\n", text):
        n, hd = m.group(1), m.group(2)
        line = text[:m.start()].count("\n") + 1
        if n.endswith(".gen"):
            out.append((n, hd, line))
        elif not n.endswith(".pack") and "." in n:
            helpers.setdefault(n.rsplit(".", 1)[0], []).append(n)
    return out, helpers


CERT_TAIL = "end\n\nend ArithImpl\n\nend TC0SubExp\n"


def cert_file(libfile, imports, text, state):
    """The certificate module `Arith/<libfile>Cert.lean` of a twin (U3 part CS): one certificate
    per generator, in the order of the twin. `state[name]`: `{"hole": [lines] | None, "prims":
    [...]}`; a statement that cannot be written stands as a `-- NONE:` comment."""
    gens, helpers = twin_gens(text)
    packs = set(re.findall(r"(?m)^def ([\w'.₀-₉]+\.pack)\b", text))
    imps = ["TC0SubExp.Uniform.Arith." + libfile] + imports
    o = "\n".join("import " + m for m in imps) + "\n\n"
    o += "/-!\n# Certificates of the generators of `Arith/" + libfile + ".lean`\n\n"
    o += prose("Every generator of the twin `TC0SubExp/Uniform/Arith/" + libfile + ".lean`, in its "
              "order, with the certificate that it is polynomial-time in the model of the context, as "
              "a function of its data ("
              "one hypothesis per argument, families uncurried, no hypothesis about another "
              "generator, `@[fun_prop]`, the carry generator at `carryRecGen τ`). Written by "
              "`script/genpack2.py` (`twin-cert`). A certificate that `bitseq_cert [X.gen, X.pack]` "
              "proves (`bitseq_cert2`) is proved; the others are holes (`:= by` and one hole line, with `-- HINT:` and "
              "`-- TEMPLATE:` lines above) to be filled; a generator without a statement stands as a "
              "`-- NONE:` comment.", 0, 0)
    o += ("\n-/\n\nnamespace TC0SubExp\n\nopen Formula PTK\n\nnamespace ArithImpl\n\nsection\n\n"
          "variable [PolyTimeFormulaModel] {α U : Type} [HasCode α] [HasCode U] [DecidableEq U]\n\n")
    blocks = []
    for n, hd, line in gens:
        st = state.get(n, {})
        base = n[:-4]
        text_, why = twin_cert(n, hd, extra_unfold=helpers.get(base, []),
                               prims=st.get("prims", []), hole=st.get("hole"),
                               has_pack=(base + ".pack") in packs, pow2=st.get("pow2", False),
                               hq=st.get("hq", False))
        if text_ is None:
            short = re.sub(r"^(_root_\.)?(TC0SubExp\.)?(PTK\.)?", "", n)
            blocks.append(textwrap.fill(f"-- NONE: {short}: {why}", width=WIDTH, subsequent_indent="-- ",
                                       break_long_words=False, break_on_hyphens=False))
        else:
            blocks.append(text_)
    return o + "\n\n".join(blocks) + "\n\n" + CERT_TAIL


def twin_header(libfile, imports, title=None):
    """The head of a twin module `TC0SubExp/Uniform/Arith/<File>.lean` (U3, part S): imports, the
    module docstring, the opening of the namespaces."""
    imps = ["TC0SubExp.Uniform", "TC0SubExp.ArithImpl." + libfile] + imports
    text = "\n".join("import " + m for m in imps) + "\n\n"
    text += "/-!\n# " + (title or f"The derivations of `ArithImpl/{libfile}.lean` named") + "\n\n"
    text += fill(f"The twin of `TC0SubExp/ArithImpl/{libfile}.lean`: for every statement that "
                 "produces a derivation, in the order of the library file, a pack (`X.pack`), its "
                 "generator (`X.gen`), the statement with the generator named, and the statement "
                 "of the library recovered from it. Written by `script/genpack2.py`; a pack is "
                 "either the proof of the library after renaming, or a hole (`:= by` `sorry`, "
                 "with `-- HINT:` and `-- TEMPLATE:` lines above it) to be filled; a statement "
                 "that the script cannot write stands as a `-- NONE:` comment.", 0, 0)
    text += "\n-/\n\nnamespace TC0SubExp\n\nuniverse u v\n\nopen Formula PTK\n\nnamespace ArithImpl\n\n"
    return text


LAWVAR = """/-- The type of variables of a law (the packs of laws over a concrete type of variables). -/
abbrev lawVarOf {W : Type} (_ : Law W) : Type := W

"""


TWIN_TAIL = "end ArithImpl\n\nend TC0SubExp\n"


def main_twin_cert(argv):
    """`genpack2.py twin-cert FILE [--import M …] [--state S.json]`: the certificate module of the
    twin `TC0SubExp/Uniform/Arith/FILE.lean` on stdout."""
    import json
    ap = argparse.ArgumentParser(prog="genpack2.py twin-cert")
    ap.add_argument("libfile")
    ap.add_argument("--import", dest="imports", action="append", default=[])
    ap.add_argument("--state", help="JSON: generator name -> {hole: [lines] | null, prims: [..]}")
    a = ap.parse_args(argv)
    state = json.load(open(a.state)) if a.state else {}
    text = open(f"TC0SubExp/Uniform/Arith/{a.libfile}.lean").read()
    print(cert_file(a.libfile, a.imports, text, state), end="")


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "twin-cert":
        return main_twin_cert(sys.argv[2:])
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
    ap.add_argument("--renames-file", help="a file of OLD=NEW lines")
    ap.add_argument("--stub", default="", metavar="NAME,NAME",
                    help="write these names as stubs (the pack is `sorry`, marked `-- STUB`)")
    ap.add_argument("--optimistic", default="", metavar="NAME,NAME",
                    help="stubs flagged optimistic in addition to those that the script detects")
    ap.add_argument("--cert-import", action="store_true", help=argparse.SUPPRESS)
    a = ap.parse_args()
    ren = [r.split("=", 1) for r in a.rename]
    if a.renames_file:
        ren += [l.strip().split("=", 1) for l in open(a.renames_file) if "=" in l]
    g = Gen([a.libfile] + a.lib, ren)
    stubs, opt = set(filter(None, a.stub.split(","))), set(filter(None, a.optimistic.split(",")))
    blocks = []
    for n in a.names:
        t = g.find(n)
        mark = None
        if n in stubs:
            mark = "optimistic" if (n in opt or (t is not None and t.optimistic)) else "stub"
        if not a.only_cert:
            blocks.append(g.emit(n, ["-- HINT: [C] hole written by `--stub`"] if mark else None))
        if a.cert or a.only_cert:
            blocks.append(g.cert(n, mark))
    body = "\n\n".join(blocks)
    if a.wrap:
        cmd = " ".join(["python3 script/genpack2.py"] + [x if " " not in x else f'"{x}"'
                                                         for x in sys.argv[1:]])
        head = "\n".join(f"import {m}" for m in a.imports) + "\n\n/-!\n# " + a.wrap + "\n\n"
        head += fill("Written by `script/genpack2.py` from the declarations "
                     + ", ".join(f"`{n}`" for n in a.names) + " of the library, "
                     "with no change by hand afterwards. "
                     "The command:", 0, 0) + "\n\n" + fill("`" + cmd + "`", 0, 0) + "\n-/\n\n"
        head += "namespace TC0SubExp\n\n" + ("" if a.only_cert else "universe u v\n\n")
        head += "open Formula PTK\n\nnamespace ArithImpl\n\n"
        if a.only_cert:
            # genpack2 (from part N): the global instance `Bridge.model` would be the model of
            # every `PolyTime`; removed in a section (closed before `end ArithImpl`)
            head += "section\n\nattribute [-instance] Bridge.model\n\n"
            head += "variable [PolyTimeLawModel] {α U : Type} [HasCode α] [HasCode U]\n\n"
        body = head + body + ("\n\nend" if a.only_cert else "") + "\n\nend ArithImpl\n\nend TC0SubExp"
    print(body)


if __name__ == "__main__":
    main()
