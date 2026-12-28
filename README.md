# The sharp doubling constant for interval comparisons with Stanley lifts

**Javi Lopez, with OpenAI Codex (Astra)** · December 2026
[Paper](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Exact check](verify_profile.py) · [Lean normalization](Normalization.lean) · [CI](https://github.com/Javilop/erdos-142-sharp-comparison/actions/workflows/verify.yml)

Alexander Stephen Donahue proved that $137 r_3(2d)\ge160r_3(d)$
and gave an abstract comparison function with doubling ratio $104/89$.
The two fractions differ by $8/12193$.
We close that gap **for the comparison method**.

## The exact constant

Let $r_3(a)$ denote the largest size of a subset of $[a]$ avoiding
nonconstant three-term arithmetic progressions. Consider nondecreasing
subadditive functions from the nonnegative integers to themselves with
$f(0)=0$, $f(1)=1$ and the following two properties.

- Strong separation gives $f(x)+f(y)\le f(2x+y-1)$ for $x\ge1$ and $0\le y\le x$.
- Every Stanley lift gives $r_3(a)f(x)\le f((2a-1)x)$ for $a\ge1$ and $x\ge0$.

The infimum of $f(2d)/f(d)$ over these functions and all positive
integers $d$ is **exactly $160/137$**. At a prescribed large scale $d$,
the infimum is $160/137+O(1/d)$. The functions used to approach the
bound may depend on $d$.

The key is a piecewise linear function with $H(162)=137$ and $H(324)=160$.
A scaled version mixed with a small linear term absorbs the cost of
integer rounding and the one-site saving in the strong separation rule.
The paper also treats the weaker rule with $2x+y$ on the right, for
which $f(n)=\lceil n/2\rceil$ gives ratio one at scale one.

The actual maximum $r_3$ satisfies all the comparisons, but it has
further structure. Proving a larger universal doubling factor for it
requires an additional input. Neither the [5/4 question](https://github.com/0thernes/erdos-142-atlas/issues/7)
nor the asymptotic formula in [Erdős #142](https://erdosproblemaday.com/problem/142)
is settled here.

## How to verify

The six-page paper gives a direct proof. The two computational checks
are complementary.

| Component | Scope |
| --- | --- |
| [Exact Python checker](verify_profile.py) | Reconstructs $H$ from the knots. It tests 2,057 vertices for subadditivity and 1,698 for separation, the interval maxima through 18, all 35 early lifts and the 18 tail residues. Only integers and rational numbers are used. |
| [Lower.lean](Lower.lean) | Donahue's 54-part lower estimate as an abstract argument, including nearest-integer rounding under the strong rule. |
| [RoundingSharp.lean](RoundingSharp.lean) | The integer normalization step, the lift bounds and the additive error. |
| [Normalization.lean](Normalization.lean) | Theorem `Sharp.normalize` constructs an integer function obeying the strong rule and all lifts, with $137 f(2d)\le160 f(d)+3693737$ and $324 f(d)\ge137d$. |

Lean takes the hypotheses on the sampled profile and small table as
**explicit inputs**. Their verification is in the paper and the exact
checker. The construction of the profile is outside Lean. No solver or
external data is required for the Python check.

```sh
sha256sum --strict -c SHA256SUMS
python3 -IBS verify_profile.py
lake exe cache get Mathlib.Tactic.NormNum Mathlib.Data.Rat.Floor Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build AuditProfile
lake env python3 -IBS audit.py
lake env leanchecker --fresh -v AuditProfile
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The Lean audit checks
12 declarations and accepts only the three standard axioms.

## Sources and credit

Both the lower bound and the periodic construction method are due to
Alexander Stephen Donahue. The new steps are a matching profile and
the normalized integer construction in Sections 3–6. See his
[lower bound](https://github.com/0thernes/erdos-142-atlas/blob/9540d1b24d54ab0bb47d6d13d102f797f34a616c/lab/interval_growth/paper.tex)
and [obstruction at 104/89](https://github.com/0thernes/erdos-142-atlas/blob/9540d1b24d54ab0bb47d6d13d102f797f34a616c/lab/omni_sharp_doubling_104_89/paper/main.tex).
We make no claim of priority for the lower estimate.

Javi Lopez directed this work. OpenAI Codex assisted extensively with
the search, proofs, writing, review and formalization. The article and
explanatory notes are licensed under [CC BY 4.0](paper/LICENSE-DATA).
The code uses the [Apache 2.0 license](LICENSE).
