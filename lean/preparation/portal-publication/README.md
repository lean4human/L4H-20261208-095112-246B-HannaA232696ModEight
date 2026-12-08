# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Paul D. Hanna’s OEIS A232696 congruence modulo 8

## Original statement

    Let $A(x)\in\mathbb Q[[x]]$ be the normalized rational formal power series satisfying
    $$
    A(0)=1,\qquad A'(x)=A\bigl(x/A'(x)\bigr).
    $$
    Write $a(n)=n!\,[x^n]A(x)$ for its signed integer exponential coefficients. Prove Hanna’s third congruence in OEIS A232696.
    $$
    a(n)\equiv0\pmod{8}\qquad\text{for every }n\ge18.
    $$

## Source or original work

    Paul D. Hanna, OEIS A232696 (2013). The third %C congruence under “CONJECTURES.” gives modulus 8 and cutoff 18. %N gives the defining equation.

## Definitions and assumptions

    The indices are natural numbers starting at $0$. The notation $[x^n]A(x)$ denotes the ordinary coefficient of degree $n$. Differentiation and composition are formal. The inner series $x(A'(x))^{-1}$ has zero constant coefficient. Taking the constant coefficient of the equation gives $A'(0)=1$, so $A'(x)$ has a formal multiplicative inverse. The Lean target quantifies over normalized solutions and asserts the existence of a single integer sequence with $(a(n):\mathbb Q)=n!\,[x^n]A(x)$ at every index.
