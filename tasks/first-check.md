# EM-01 · A first independent check

[Check index](README.md) · [Input](#input)

The project started with [Problem 1 on Chao Xu’s Open Problems page](https://chaoxu.prof/pages/open-problems.html). This exercise tests a particular determinant calculation on one bipartite graph. **All the data are below.** You can do the first pass in a new chat without cloning the repository or signing in.

> Work only from this page until your first result is saved. Choose one route. Keep the other route separate for comparison. Return a short note and runnable code that checks the answers exactly. Please leave publication and the choice of public name to me.

Rows and columns are numbered 0 through 10. The entry at row $i$, column $j$ is a dot for no edge, B for blue or R for red. A perfect matching selects one entry in each row and column, using no dots. Define $A_{ij}$ to be zero for a dot, $(t+i)^j$ for B and $x(t+i)^j$ for R. At exponent zero use the constant polynomial one.

1. How many perfect matchings use exactly two red edges? Give a permutation witness if possible.
2. For the same input, is the coefficient of $x^2$ in $\det A$ identically zero as a polynomial in $t$? Include a verifiable certificate.
3. Swap the first two input rows and **recompute the weights using the new row indices**. Answer both questions again.

**Route A** enumerates the allowed permutations and expands the signed terms with integer coefficients. **Route B** counts with a subset recurrence and evaluates integer determinants followed by interpolation. Justify any degree bounds. You can choose another method.

Save the input version, answers, commands, proof or certificate, and limits of your check. Only then compare. If you disagree, check the row indices and signs first. A result on this example alone cannot decide the general problem.

## Input

[EM-01.json · bfe9ab88c](https://github.com/fermionoid/deterministic-exact-matching/blob/bfe9ab88cbb216dc49882aa638ce111fa2014743/tasks/EM-01.json)

~~~json
{
  "red_target": 2,
  "rows": [
    "BBBRRR.....",
    ".RBRRR.....",
    "BBBRRR.....",
    "...BBBRRRRR",
    "....RBRRRRR",
    "...BBBRRRRR",
    "RRR...BBBBR",
    "RRR...BBBBR",
    "RRR......RB",
    "RRR...BBBBR",
    "RRR...BBBBR"
  ]
}
~~~

## After the first pass

[Comparison code](../research/verify_interpolation.py) · [Research record](../CONTRIBUTING.md)
