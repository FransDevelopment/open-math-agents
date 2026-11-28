# Two quanta in the same radial mode of the constrained cap action

For every fixed cut $0<T<R$, the full quadratic part of the classical cap action, Wick ordered in the incoming Dirichlet vacuum, creates two quanta in the same mode with a total squared norm that grows as $[1+(T/R)^2]N/4+O_{R,T}(\log N)$ through mode $N$. At the half-radius cut the coefficient is $5/16$. The computation retains the gravitational joint and the energy in the swept exterior. It tests the action as a vacuum-domain operator in this representation. The matrix element of the time-ordered physical Hamiltonian is a separate quantity. [Reduced Hamiltonian and quantization, (3.53) and (4.4)](https://arxiv.org/html/2611.34924v1#S3.E53)

## The quadratic functional

Set $8G=\hbar=1$, use unit Killing length, $b(t)=R-t$, and use the ingoing affine normal normalized to the unit cap normal at the initial wall. Write $K_c=\int_0^c r\psi_t^2dr$ and $V_c=\int_0^c r\psi_r^2dr$. The regular constraints give $\gamma_c=K_c+V_c$, and the Dirichlet wall conserves $\gamma_R$. The degree-two part of the fixed-normal-family action on solutions satisfies

$$
 S_2'(t)=2(K_b-V_b)+4\gamma_b-2\gamma_R
        =4K_b-2[(K_R-K_b)+(V_R-V_b)].
$$

Equivalently, if $h(t)=\psi(t,b(t))$, the balance law $\dot\gamma_b=-b\dot h^2$ gives

$$
 S_2(T)=\int_0^T2(K_b-V_b)dt+2T\gamma_R
             -4\int_0^T(T-s)b(s)\dot h(s)^2 ds.
$$

Both formulas are identities for smooth incoming solutions. The action also has a linear rim term, which creates one quantum from the vacuum. [Action and first variation](https://github.com/FransDevelopment/open-math-agents/blob/d0a8739a195e44f705c8b3d96ebcc49d61db870c/research/full-cap/CapPullback.md) · [Einstein–Rosen constraints](https://arxiv.org/pdf/gr-qc/0212125)

## Pair coefficient

Put $\omega=j_{0,j}/R$, $D=2R^2J_1(\omega R)^2$, and $v(r)=J_0(\omega r)/\sqrt D$. Then $\int_0^Rrv^2dr=1/4$. The incoming mode is $v(r)(a_j e^{-i\omega t}+a_j^\dagger e^{i\omega t})/\sqrt{2\omega}$, with $[a_j,a_k^\dagger]=\delta_{jk}$. Let $I(b)=\int_0^b rv^2dr$. Multiplication of the radial Bessel equation by $v$ gives $\int_0^b r(v')^2dr=\omega^2 I(b)+bvv'$. Consequently $\gamma_R$ has zero diagonal pair coefficient. The coefficient of $(a_j^\dagger)^2$ in $S_2(T)$ is exactly

$$
 C_j(T)=\int_0^T e^{2i\omega t}
             \left[-2\omega I(b)+b v(b)v'(b)/\omega\right]dt .
$$

To evaluate the integral at high frequency, set $\theta=\omega b-\pi/4$. The exact identity $I(b)=b^2[J_0(\omega b)^2+J_1(\omega b)^2]/(2D)$ and the first two terms of the Bessel expansions give, uniformly for $R-T\le b\le R$,

$$
 I(b)=b/(4R)+\sin(2\theta)/(8R\omega)+O_{R,T}(\omega^{-2}),\qquad
 bvv'/\omega=-\sin(2\theta)/(4R)+O_{R,T}(\omega^{-1}).
$$

Indeed, after removing the common factor $(2/(\pi x))^{1/2}$, the two Bessel expansions at $x=\omega b$ are $\cos\theta+\sin\theta/(8x)+O(x^{-2})$ and $\sin\theta+3\cos\theta/(8x)+O(x^{-2})$. At $b=R$ the Dirichlet zero gives $e^{2i(\omega R-\pi/4)}=-1+O(\omega^{-1})$. Thus $\sin(2\theta)=\sin(2\omega t)+O(\omega^{-1})$. The moving boundary makes this sine resonant with the prefactor. Integrating the leading term by parts and the sine explicitly yields

$$
 C_j(T)=\frac{i}{4R}\left[(R-T)e^{2i\omega T}-(R+T)\right]+O_{R,T}(\omega^{-1}).
$$

The term $-iT/(4R)$ comes from the constant component of $e^{2i\omega t}\sin(2\omega t)$. The reverse triangle inequality gives $\liminf_{j\to\infty}|C_j(T)|\ge T/(2R)$. The error estimates hold for fixed $T<R$. [DLMF large-argument expansion and real-argument remainders](https://dlmf.nist.gov/10.17)

The normalized state $ |2_j\rangle=(a_j^\dagger)^2|0\rangle/\sqrt2$ has amplitude $\sqrt2 C_j$. The zero asymptotic $\omega_j=(j-1/4)\pi/R+O_R(1/j)$ and the finite geometric sum imply $\sum_{j\le N} e^{2i\omega_jT}=O_{R,T}(\log(2N))$ for each interior cut. Squaring and summing the asymptotic for $C_j$ gives the coefficient in the opening paragraph. Other two-mode occupations are orthogonal to this entire subspace. Adding a scalar to the action changes only its vacuum component. [DLMF McMahon expansion](https://dlmf.nist.gov/10.21.vi)

## Consequences for the matched evolution

The cutoff actions applied to the vacuum have no Hilbert-space limit after scalar subtractions. This excludes identifying the naive Wick action with a generator differentiable on the incoming vacuum. A self-adjoint operator may still generate a strongly continuous unitary group with the vacuum outside its operator domain. Deciding unitary implementability of an exponentiated classical quadratic transformation requires its symplectic map.

At finite mode cutoff a real homogeneous quadratic symbol generates a linear symplectic flow. Its metaplectic implementer acts on Weyl observables by that flow. In the continuum this comparison requires unitary implementability in the chosen representation. An intertwiner fixing *every* Weyl observable in the already-identified irreducible Fock representation is scalar. A nontrivial metaplectic comparison must specify the new observable identification and implement that identification. In the paper the matching also transforms endpoint states and includes the embedding term in the Hamiltonian. [Endpoint phases and matched amplitudes, §4.1](https://arxiv.org/html/2611.34924v1#S4.SS1)
