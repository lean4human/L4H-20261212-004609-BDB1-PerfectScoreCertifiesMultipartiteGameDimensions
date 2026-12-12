# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does a perfect score certify the dimensions of the state and measurement in the multipartite game?

## Original statement

    The receiver wins by outputting the string $C(x,y)$ specified by the following identities in $\mathbb Z_d$.
    
    $$C_1(x,y)=\sum_{i=1}^{n}x_i,\qquad C_k(x,y)=y_k-y_1\quad (2\le k\le n).$$
    
    The encoded state and the average winning probability are
    
    $$\sigma_{x,y}=\left(\bigotimes_{k=1}^n\mathcal T^{(k)}_{x_k,y_k}\right)(\rho),
    \qquad
    \mathcal A_{n,d}=\frac{1}{d^{2n}}\sum_{x,y\in(\mathbb Z_d)^n}
      \operatorname{tr}\!\left(\sigma_{x,y}M_{C(x,y)}\right).$$
    
    For every choice of parameters, spaces, shared state, local channels and joint POVM above, does $\mathcal A_{n,d}=1$ force both of the following dimension bounds?
    
    $$
    \dim\!\left(\bigotimes_{k=1}^n H_k\right)=\prod_{k=1}^n a_k\ge d^n,
    \qquad
    \dim\!\left(\bigotimes_{k=1}^n Q_k\right)=\prod_{k=1}^n q_k\ge d^n\;?
    $$

## Source or original work

    Tavakoli, Abbott, Renou, Gisin and Brunner, Semi-device-independent characterisation of multipartite entangled states and measurements, first arXiv version, 2018, fourth PDF page, third question in the Conclusion.

## Definitions and assumptions

    Let $n,d\ge 2$ be integers and write $\mathbb Z_d=\mathbb Z/d\mathbb Z$. For each party $k$, let $H_k$ be the finite-dimensional space of its share of the source state, of arbitrary positive dimension $a_k$. Let $Q_k$ be the space sent to the receiver, of dimension $q_k$ with $1\le q_k\le d$. The parties share an arbitrary positive semidefinite state $\rho$ of trace one on $\bigotimes_{k=1}^n H_k$.
    
    The strings $x,y\in(\mathbb Z_d)^n$ are independent and uniform. Party $k$ receives only $(x_k,y_k)$ and applies an arbitrary completely positive trace-preserving map $\mathcal T^{(k)}_{x_k,y_k}$ from operators on $H_k$ to operators on $Q_k$. The parties have no other communication. The receiver applies an arbitrary joint POVM $(M_b)_{b\in(\mathbb Z_d)^n}$ on $\bigotimes_{k=1}^n Q_k$ with $M_b\succeq 0$ and $\sum_b M_b=I$.
