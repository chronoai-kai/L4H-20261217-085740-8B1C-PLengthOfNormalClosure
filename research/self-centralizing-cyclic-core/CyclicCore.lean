import Target
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group

namespace KourovkaPLength

variable {H : Type} [Group H]

private theorem one_step (p : ℕ)
    (indexOk : Nat.Coprime (Nat.card H) p ∨ ∃ j : ℕ, Nat.card H = p ^ j) :
    pLengthAtMost p 1 H := by
  classical
  by_cases trivial : (⊥ : Subgroup H) = ⊤
  · refine ⟨0, fun _ => ⊤, rfl, trivial.symm, ?_, by simp⟩
    exact fun i hi => (Nat.not_lt_zero i hi).elim
  · let N : ℕ → Subgroup H := fun i => if i = 0 then ⊤ else ⊥
    refine ⟨1, N, by simp [N], by simp [N], ?_, ?_⟩
    · intro i hi
      have hi' : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      simp only [N, zero_add, ite_eq_left rfl, Nat.one_ne_zero, ite_false]
      refine ⟨lt_of_le_of_ne bot_le trivial, inferInstance, ?_⟩
      rw [Subgroup.relIndex_top_right, Subgroup.index_bot]
      exact indexOk
    · calc
        ((Finset.range 1).filter (fun i => p ∣ (N (i+1)).relIndex (N i))).card
          ≤ (Finset.range 1).card := Finset.card_filter_le _ _
        _ = 1 := Finset.card_range _

private theorem commute_mulAut_of_cyclic {V : Type*} [Group V] [IsCyclic V]
    (f g : MulAut V) : Commute f g := by
  obtain ⟨a, generator⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic V)
  have generated (v : V) : ∃ k : ℤ, a ^ k = v := by
    have hv : v ∈ Subgroup.zpowers a := generator.symm ▸ Subgroup.mem_top v
    exact hv
  obtain ⟨r, hr⟩ := generated (f a)
  obtain ⟨s, hs⟩ := generated (g a)
  have equal : f (g a) = g (f a) := by
    calc
      f (g a) = a ^ (r * s) := by rw [← hs, map_zpow, ← hr, ← zpow_mul]
      _ = a ^ (s * r) := by rw [mul_comm]
      _ = g (f a) := by rw [← hr, map_zpow, ← hs, ← zpow_mul]
  apply MulEquiv.ext
  intro v
  obtain ⟨k, rfl⟩ := generated v
  change f (g (a ^ k)) = g (f (a ^ k))
  simp only [map_zpow, equal]

theorem sylow_normal_of_selfCentralizing_cyclic
    {G : Type} [Group G] {p : ℕ} (P : Sylow p G)
    (V : Subgroup G) [V.Normal] [IsCyclic V] (pV : IsPGroup p V)
    (selfCentralizing : Subgroup.centralizer (V : Set G) ≤ V) :
    (P : Subgroup G).Normal := by
  let f : G →* MulAut V := MulAut.conjNormal
  have leP : V ≤ (P : Subgroup G) := pV.le_sylow_of_normal P
  refine ⟨fun x hx g => ?_⟩
  let c := g * x * g⁻¹ * x⁻¹
  have cInKer : f c = 1 := by
    have commute := (commute_mulAut_of_cyclic (f g) (f x)).eq
    simp only [c, map_mul, map_inv]
    rw [commute]
    group
  have central : c ∈ Subgroup.centralizer (V : Set G) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have point := MulEquiv.congr_fun cInKer ⟨y, hy⟩
    have eq : c * y * c⁻¹ = y := congrArg (fun z : V => z.val) point
    calc
      y * c = (c * y * c⁻¹) * c := by rw [eq]
      _ = c * y := by group
  have inP : c ∈ (P : Subgroup G) := leP (selfCentralizing central)
  have prod := (P : Subgroup G).mul_mem inP hx
  have eq : c * x = g * x * g⁻¹ := by dsimp [c]; group
  exact eq ▸ prod

theorem normalClosure_length_one_of_selfCentralizing_cyclic
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (V : Subgroup G) [V.Normal] [IsCyclic V] (pV : IsPGroup p V)
    (selfCentralizing : Subgroup.centralizer (V : Set G) ≤ V) (A : Subgroup P) :
    pLengthAtMost p 1 (Subgroup.normalClosure ((P : Subgroup G).subtype '' (A : Set P))) := by
  let K := Subgroup.normalClosure ((P : Subgroup G).subtype '' (A : Set P))
  have normalP := sylow_normal_of_selfCentralizing_cyclic P V pV selfCentralizing
  have le : K ≤ (P : Subgroup G) := Subgroup.normalClosure_le_normal
    (by rintro _ ⟨a, _, rfl⟩; exact a.property)
  have pK := P.isPGroup'.to_le le
  exact one_step p (Or.inr (IsPGroup.iff_card.mp pK))

end KourovkaPLength

#print axioms KourovkaPLength.sylow_normal_of_selfCentralizing_cyclic
#print axioms KourovkaPLength.normalClosure_length_one_of_selfCentralizing_cyclic
