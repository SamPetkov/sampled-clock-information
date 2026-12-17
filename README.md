# What discrete samples reveal about a common clock

[Lean proofs](lean/) · [Scope and assumptions](lean/SCOPE.md) · [Axiom checks for 66 declarations](lean/VERIFICATION.md) · [Replay instructions](lean/REPLAY.md)

A reaction system can make several jumps between two observations. If two paths reach the same endpoint after different numbers of jumps, the endpoint hides information about the common rate. The paper relates the first such ambiguity to the leading loss of Fisher information. It also studies the additional loss from unequal holding times and the information in sampled counts of an Ehrenfest chain.

<!-- mathematical-illustration -->
## If a switch reads OFF twice, how likely is it that nothing happened?

Suppose a switch flips at random, once per second on average. You see OFF both times you look. With a gap of 0.7 seconds, there’s about an 80% chance it stayed put. At 3.5 seconds, that chance drops to just 6%. Both observations fit any even number of flips.

If you’re trying to learn the flip rate, those missing counts matter. Petkov shows how the shortest ambiguity between different jump counts determines the leading loss of Fisher information in a model with known jump types. In more general finite chains, time spent in each state can carry extra information. The paper also bounds how much survives when you sample only the number of switches that are ON.

![As the gap between OFF readings grows, the probability of zero flips falls and histories with two, four or more flips become more likely.](docs/intuition/motion.gif)

For a single switch in the symmetric Ehrenfest model, the paths illustrate possible jump times and the bars give the conditional probabilities of the flip counts rounded for display.

[Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Preprint

[Samuil Petkov](https://orcid.org/0009-0009-9889-253X), École normale supérieure, Université PSL, Paris, France. [*Finite-resolution information about a common clock: alias depth, holding-time loss, and the sampled Ehrenfest chain*](https://hexagonmath.org/abs/2611.00663v1). Hexagon 2611.00663v1, 19 November 2026. [PDF](https://hexagonmath.org/pdf/2611.00663v1) · [LaTeX](paper/main.tex)

## Reproduce the exact comparisons

These commands need only the Python standard library. Run them from the repository root with assertions enabled.

~~~sh
python -B checks/check_envelope.py
python -B checks/check_exact.py
~~~

[The first calculation](checks/check_envelope.py) enumerates two laws with identical means and covariance matrices. For the three marks $(1,0)$, $(0,1)$ and $(-1,-1)$ with equal probabilities, the first unequal-length alias is a three-step return. Adding their negatives and using equal probabilities creates two-step aliases. The leading information losses in the [frozen-intensity experiment](paper/sec_alias.tex) are $\lambda^2/3$ and $\lambda/2$, respectively.

The same program evaluates the [Ehrenfest likelihood](paper/sec_ehr_protocol.tex) in 21 cases. For a single particle, let $p=(1-e^{-2t})/2$ be the chance of an odd number of flips in a sampling interval. Choosing rational $p$ makes $e^{4t}=(1-2p)^{-2}$ rational. Dividing the [Gaussian envelope](paper/finite_gaussian_main.tex) by $t$ therefore makes both bounds and the information between them exactly computable.

| Population $n$ | Flip probability $p$ | Retained fraction divided by time $R_n(nt)/t$ |
| ---: | ---: | ---: |
| 1 | 1/4 | 4/3 |
| 2 | 1/4 | 14/15 |
| 3 | 1/4 | 428/627 |

The script differentiates the binomial transition kernel, checks the backward equation and compares the answer to an [independent calculation from the endpoint sum and difference](checks/check_exact.py). The latter uses the score for $\log p$. Multiplying its information by $((1-2p)/p)^2$ converts it to information for $t$.

## Run all checks

The full suite was tested with Python 3.14. In a virtual environment, run these commands from the repository root. Leave assertions enabled.

~~~sh
python -m pip install -r requirements.txt
python -B run_checks.py
~~~

[The numerical library](src/information.py) implements the finite-population and compound-Poisson formulas. [Additional routines](src/refinements.py) compute finite-generator coefficients and explore rare reversals. The [39 regression tests](tests/) include those additional examples. Some use floating-point arithmetic without interval error control. The finite examples do not prove the general expansion or uniform sampling window.

## Source and reuse

The [paper sources](paper/) reproduce the [Hexagon deposit](https://hexagonmath.org/src/2611.00663v1) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) with the contact email omitted. To build the article, run `latexmk -pdf main.tex` in `paper/` with a TeX Live installation including Biber. The manuscript retains its AI-use disclosure.

The Python files are separate research supplements. This repository makes no additional license grant for them.
