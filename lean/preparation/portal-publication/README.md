# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Must classical Markovian qudit dephasing use a phased Fourier measurement?

## Original statement

    For every finite system dimension $d\ge 3$, consider a pure dephasing protocol with a fixed ordered orthonormal dephasing basis $\{\lvert e_j\rangle\}_{j=0}^{d-1}$, an initial system state diagonal in that basis, and the same rank-one projective measurement $\{\lvert m_x\rangle\langle m_x\rvert\}_{x=0}^{d-1}$ at every intervention. Suppose the process is Markovian in the dephasing-tensor sense below and its joint measurement statistics are Kolmogorov-consistent at every order and genuinely time dependent.
    
    Must the measurement belong to the phase-modified Fourier family of Equation Thirty-Two? Equivalently, must there exist real phases $\varphi_j,\theta_x$ and a permutation $\pi$ of the outcomes such that for every $x$,
    $$
    \lvert m_x\rangle
    =\frac{e^{i\theta_x}}{\sqrt d}\sum_{j=0}^{d-1}\omega^{j\pi(x)}e^{i\varphi_j}\lvert e_j\rangle,
    \qquad
    \omega=e^{2\pi i/d} .
    $$
    Here the $\theta_x$ and $\pi$ account for global phases and labels of the same projectors.

## Source or original work

    Davide Lonigro and Dariusz Chruściński, On the classicality of quantum dephasing processes, Frontiers in Quantum Science and Technology, volume one, article 1090022, 2022. Section Five, page seventeen, the paragraph beginning These results reveal a key difference between Markovian and non-Markovian dephasing processes, through the sentence conjecturing necessity in the qudit case.

## Definitions and assumptions

    The bath is any complex Hilbert space with a density operator $\sigma$. At real time $t_0$ the state is a product, with system state $\rho=\sum_j p_j\lvert e_j\rangle\langle e_j\rvert$, $p_j\ge 0$, and $\sum_j p_j=1$. This includes the maximally mixed diagonal state. The free joint evolution is $U_{t,s}=\sum_j\lvert e_j\rangle\langle e_j\rvert\otimes U^j_{t,s}$, where the bath blocks are strongly continuous unitary propagators with identity at equal times and composition on ordered times. For a time-independent block Hamiltonian, $U^j_{t,s}=e^{-i(t-s)H_j}$ with $H_j$ self-adjoint.
    
    For any number of measurements, times $t_0\le t_1\le\cdots\le t_n$, and outcomes $x_1,\ldots,x_n$, use the retained bath throughout. Equation Two gives the joint probability by Lüders updates:
    $$
    R_0=\rho\otimes\sigma,\qquad
    Q_x=\lvert m_x\rangle\langle m_x\rvert\otimes I_B,\qquad
    R_k=Q_{x_k}U_{t_k,t_{k-1}}R_{k-1}U_{t_k,t_{k-1}}^\dagger Q_{x_k},
    \qquad P_n=\operatorname{Tr}(R_n).
    $$
    
    Markovianity here is the factorization in Equation Fourteen. For every order $n\ge 1$, every such ordered time sequence, and every pair of index histories $j_1,\ldots,j_n$ and $\ell_1,\ldots,\ell_n$, require
    $$
    \begin{aligned}
    &\operatorname{Tr}\!\left(
     U^{j_n}_{t_n,t_{n-1}}\cdots U^{j_1}_{t_1,t_0}\,
     \sigma\,(U^{\ell_1}_{t_1,t_0})^\dagger\cdots(U^{\ell_n}_{t_n,t_{n-1}})^\dagger
     \right) \\
    &\hspace{2em}=\prod_{k=1}^{n}
     \operatorname{Tr}\!\left(U^{j_k}_{t_k,t_{k-1}}\sigma
         (U^{\ell_k}_{t_k,t_{k-1}})^\dagger\right).
    \end{aligned}
    $$
    
    All-order classicality means that for every nonempty ordered schedule, every measurement position and all remaining outcomes, summing $P_n$ over the outcome at that position equals the probability with the entire intervention at that position deleted. The empty history has probability one. Genuine time dependence means that some two ordered time schedules at the same order, for the same outcome sequence, give different probabilities.

## Source attribution

Authors: Davide Lonigro, Dariusz Chruściński

Location: Section Five, page seventeen, the paragraph beginning These results reveal a key difference between Markovian and non-Markovian dephasing processes, through the sentence conjecturing necessity in the qudit case.

Lonigro and Chruściński posed the qudit necessity conjecture. Their Proposition Four dot Two proves classicality for the stated Fourier measurements under an additional common real dephasing factor condition.

Previous manuscript commit: `3217f90b995d82b8ecd2edc6b048610b8580648d`

## 中文题面

对任意有限系统维数 $d\ge 3$，考虑纯退相干协议。固定有序的退相干正交归一基 $\{\lvert e_j\rangle\}_{j=0}^{d-1}$，取在该基下对角的系统初态，并在每次干预时使用同一个秩一投影测量 $\{\lvert m_x\rangle\langle m_x\rvert\}_{x=0}^{d-1}$。设过程满足下文退相干张量意义下的马尔可夫性，且联合测量统计在任意阶都满足柯尔莫哥洛夫一致性，并且确实随时间变化。

测量是否必须属于第三十二式的带相位傅里叶族？等价地，是否必存在实相位 $\varphi_j,\theta_x$ 和结果排列 $\pi$，使下式对每个 $x$ 都成立？
$$
\lvert m_x\rangle
=\frac{e^{i\theta_x}}{\sqrt d}\sum_{j=0}^{d-1}\omega^{j\pi(x)}e^{i\varphi_j}\lvert e_j\rangle,
\qquad
\omega=e^{2\pi i/d} .
$$
其中 $\theta_x$ 和 $\pi$ 允许为同一组投影选择整体相位和结果标号。
