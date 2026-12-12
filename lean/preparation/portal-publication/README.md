# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Weinstein’s Farey sum conjecture for Lucas numbers

## Original statement

    Does the following identity hold for every integer $i>1$?
    
    $$
    \Pi\bigl(m_F(f_i+f_{i+2})\bigr)=
    \Pi\bigl(m_F(f_i)\bigr)\oplus\Pi\bigl(m_F(f_{i+2})\bigr).
    $$

## Source or original work

    F. V. Weinstein, Notes on Fibonacci Partitions, thirteenth arXiv revision, 12 May 2018. Section Eight, Remark Eight dot Two, the Farey sum assertion introduced by Moreover.

## Definitions and assumptions

    Let $f_0=f_1=1$ and $f_{j+2}=f_{j+1}+f_j$ for every integer $j\ge 0$. For each positive integer $n$, let $F(n)$ count the finite sets of positive indices whose Fibonacci weights sum to $n$. For an integer $k\ge 2$, put
    $$
    m_F(k)=\min\{n\in\mathbb Z_{>0}:F(n)=k\}.
    $$
    
    Write the unique Zeckendorf expansion of $n$ as
    $$
    n=\sum_{j=1}^{h}f_{z_j},\qquad h\ge 1,\quad z_1\ge 1,\quad z_{j+1}-z_j\ge 2\quad(1\le j<h).
    $$
    Set $a_1=\lfloor(z_1-1)/2\rfloor+1$ and $a_j=\lfloor(z_j-z_{j-1})/2\rfloor+1$ for $2\le j\le h$. Split the list of coefficients between $a_j$ and $a_{j+1}$ exactly when $z_j$ and $z_{j+1}$ have different parity. For each resulting block $(b_1,\ldots,b_\ell)$, define its rational value by
    $$
    r_0=0,\qquad r_t=\frac{1}{b_{\ell+1-t}-r_{t-1}}\quad(1\le t\le\ell),\qquad
    \pi(b_1,\ldots,b_\ell)=r_\ell.
    $$
    Let $\Pi(n)$ be the ordered list of these rational values. Identify a rational number with a list of length one. For reduced fractions $a/b$ and $c/d$ with positive denominators, define their Farey sum by
    $$
    \frac{a}{b}\oplus\frac{c}{d}=\frac{a+c}{b+d}.
    $$
    For every integer $j\ge 2$, $\Pi(m_F(f_j))$ has length one, so the two inputs to the Farey sum below are rational numbers.
