# Lifting a $p$-length bound through a normal $p'$-subgroup

Let $f:G\to Q$ be surjective and suppose its kernel has order
prime to $p$. Lean verifies that any bound for the frozen
p-length of $Q$ also bounds that of $G$. Pull the subnormal chain
in $Q$ back through $f$. Surjectivity preserves strictness,
normality of each step, and the relative indices. The pulled-back
chain ends at the kernel. If that kernel is nontrivial, append a
final step to the identity, whose index is prime to $p$.

This reduces the fixed-prime question to ambient groups with
$O_{p'}(G)=1$. Quotient by $O_{p'}(G)$. The image of a Sylow
$p$-subgroup is Sylow and the map is injective on it. Thus
the image of $A$ remains normal in the image of $P$ and has
the same exponent. Its normal closure is the image of
$\langle A^G\rangle$. The restricted quotient on that closure
has kernel contained in $O_{p'}(G)$, so a bound for the image
lifts by the theorem. The reduction does not require $A$ to
be strongly closed.

For $p=3$, the map $S_4\to S_3$ from the action on the three
partitions into pairs has kernel $V_4$. The chain
$S_3>A_3>1$ has indices $2,3$. Pulling back and appending the
kernel step gives $S_4>A_4>V_4>1$, with indices $2,3,4$.
Each chain has one factor of $3$-power order.

Lean 4.35.0 checked QuotientLift.lean with lean --trust=0
against the admitted definitions. The audit lists propext,
Classical.choice, and Quot.sound. The translation to the
normal-closure question is the written argument above.
The bound for arbitrary normal subgroups of a Sylow subgroup
in the reduced case remains open in the work checked here.

This proof was developed in Codex using GPT-6 and is shared
under CC BY 4.0.

[Kourovka 21.64](https://arxiv.org/html/1401.0300v52#p1290.1) · [Earlier reductions and the exponent-two example](https://github.com/lean4human/L4H-20261217-085740-8B1C-PLengthOfNormalClosure/issues/2)
