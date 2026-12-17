import Target

namespace PLengthQuotientLift

variable {G Q : Type} [Group G] [Group Q]

/-- A surjection whose kernel has order prime to p lifts the same p-length bound. -/
theorem lift_bound (p b : ℕ) [Fact p.Prime] (f : G →* Q)
    (surjective : Function.Surjective f) (coprime : Nat.Coprime (Nat.card f.ker) p)
    (bound : pLengthAtMost p b Q) : pLengthAtMost p b G := by
  classical
  obtain ⟨n, N, start, finish, steps, count⟩ := bound
  let M : ℕ → Subgroup G := fun i => if i ≤ n then (N i).comap f else ⊥
  have atPosition (i : ℕ) (hi : i ≤ n) : M i = (N i).comap f := by simp [M, hi]
  have atZero : M 0 = ⊤ := by rw [atPosition 0 (Nat.zero_le n), start, Subgroup.comap_top]
  have atEnd : M n = f.ker := by
    rw [atPosition n le_rfl, finish]
    rfl
  have atNext : M (n + 1) = ⊥ := by simp [M]
  have index (i : ℕ) (hi : i < n) :
      (M (i + 1)).relIndex (M i) = (N (i + 1)).relIndex (N i) := by
    rw [atPosition _ (Nat.succ_le_of_lt hi), atPosition _ hi.le, Subgroup.relIndex_comap,
      Subgroup.map_comap_eq_self_of_surjective surjective]
  have liftStep (i : ℕ) (hi : i < n) :
      M (i + 1) < M i ∧ ((M (i + 1)).subgroupOf (M i)).Normal ∧
        (Nat.Coprime ((M (i + 1)).relIndex (M i)) p ∨
          ∃ j : ℕ, (M (i + 1)).relIndex (M i) = p ^ j) := by
    obtain ⟨strict, normal, admissible⟩ := steps i hi
    refine ⟨?_, ?_, index i hi ▸ admissible⟩
    · rw [atPosition _ (Nat.succ_le_of_lt hi), atPosition _ hi.le]
      refine lt_of_le_of_ne (Subgroup.comap_mono strict.le) ?_
      intro same
      apply strict.ne
      have im := congrArg (Subgroup.map f) same
      simpa only [Subgroup.map_comap_eq_self_of_surjective surjective] using im
    · rw [atPosition _ (Nat.succ_le_of_lt hi), atPosition _ hi.le]
      refine ⟨fun y hy x => ?_⟩
      let yf : N i := ⟨f y.val, y.property⟩
      let xf : N i := ⟨f x.val, x.property⟩
      have hmem : yf ∈ (N (i + 1)).subgroupOf (N i) := hy
      have conj := normal.conj_mem yf hmem xf
      change f x.val * f y.val * (f x.val)⁻¹ ∈ N (i + 1) at conj
      change f (x.val * y.val * x.val⁻¹) ∈ N (i + 1)
      simpa only [map_mul, map_inv] using conj
  have sameCount :
      ((Finset.range n).filter fun i => p ∣ (M (i + 1)).relIndex (M i)) =
        ((Finset.range n).filter fun i => p ∣ (N (i + 1)).relIndex (N i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hd⟩
      exact ⟨hi, index i hi ▸ hd⟩
    · rintro ⟨hi, hd⟩
      exact ⟨hi, (index i hi).symm ▸ hd⟩
  by_cases kernel : f.ker = ⊥
  · refine ⟨n, M, atZero, atEnd.trans kernel, liftStep, ?_⟩
    rwa [sameCount]
  · have lastIndex : (M (n + 1)).relIndex (M n) = Nat.card f.ker := by
      rw [atNext, atEnd, Subgroup.relIndex_bot_left]
    have notDivides : ¬ p ∣ Nat.card f.ker := by
      intro h
      have gcdDiv := Nat.dvd_gcd h (dvd_refl p)
      rw [coprime.gcd_eq_one] at gcdDiv
      exact (Fact.out : p.Prime).not_dvd_one gcdDiv
    refine ⟨n + 1, M, atZero, atNext, ?_, ?_⟩
    · intro i hi
      by_cases before : i < n
      · exact liftStep i before
      · have last : i = n := by omega
        subst i
        rw [atNext, atEnd]
        exact ⟨lt_of_le_of_ne bot_le (Ne.symm kernel), inferInstance, Or.inl
          (by rwa [Subgroup.relIndex_bot_left])⟩
    · have sets :
          ((Finset.range (n + 1)).filter fun i => p ∣ (M (i + 1)).relIndex (M i)) =
            ((Finset.range n).filter fun i => p ∣ (M (i + 1)).relIndex (M i)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨le, div⟩
            by_cases before : i < n
            · exact ⟨before, div⟩
            · have last : i = n := by omega
              subst i
              rw [lastIndex] at div
              exact (notDivides div).elim
          · rintro ⟨lt, div⟩
            exact ⟨Nat.lt_succ_of_lt lt, div⟩
      rwa [sets, sameCount]

end PLengthQuotientLift

#print axioms PLengthQuotientLift.lift_bound
