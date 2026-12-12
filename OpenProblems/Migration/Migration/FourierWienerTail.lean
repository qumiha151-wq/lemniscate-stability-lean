import Migration.FourierQuarterHeat

noncomputable section
namespace MigrationGeometry.RestartDuhamel.QuarterHeat

/-- Sum the low modes by a uniform cap and the high modes by telescoping their inverse-square cap. -/
theorem ray_bound (f : ℕ→ℝ) {A B : ℝ} (N : ℕ) (hN : 0<N)
    (nonneg : ∀j,0≤f j) (low : ∀j,f j≤A) (high : ∀j : ℕ,((j:ℝ)+1)^2*f j≤B) :
    Summable f ∧ ∑' j,f j≤N*A+B/N := by
  have pN : 0<(N:ℝ) := by exact_mod_cast hN
  have hA := (nonneg 0).trans (low 0)
  have hB : 0≤B := (mul_nonneg (sq_nonneg _) (nonneg 0)).trans (high 0)
  have tail (j : ℕ) :
      f (N+j) ≤ B*((((N:ℝ)+j)⁻¹)-(((N:ℝ)+j+1)⁻¹)) := by
    let m : ℝ := N+j
    have hm : 0<m := add_pos_of_pos_of_nonneg pN (by positivity)
    have upper : (m+1)^2*f (N+j)≤B := by simpa [m] using high (N+j)
    have bound : f (N+j)*(m+1)*m≤B :=
      (show f (N+j)*(m+1)*m≤(m+1)^2*f (N+j) by
        nlinarith only [mul_nonneg (nonneg (N+j)) (show 0≤m+1 by linarith)]).trans upper
    change f (N+j)≤B*(m⁻¹-(m+1)⁻¹)
    have repr : B*(m⁻¹-(m+1)⁻¹)=B/((m+1)*m) := by
      field_simp [hm.ne',(show 0<m+1 by linarith).ne']; ring
    rw [repr,le_div_iff₀ (mul_pos (by linarith) hm)]
    linarith only [show f (N+j)*((m+1)*m)=f (N+j)*(m+1)*m by ring,bound]
  have segment (m : ℕ) : ∑j∈Finset.range m,f (N+j)≤B*((N:ℝ)⁻¹-((N:ℝ)+m)⁻¹) := by
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [Finset.sum_range_succ]
      push_cast
      rw [←add_assoc (N:ℝ) m 1]
      exact (add_le_add ih (tail m)).trans_eq (by ring)
  have init (m : ℕ) : ∑j∈Finset.range m,f j≤m*A := by
    simpa using Finset.sum_le_sum (s:=Finset.range m) (g:=fun _=>A) (fun j _=>low j)
  have all (m : ℕ) : ∑j∈Finset.range m,f j≤N*A+B/N := by
    by_cases h : m≤N
    · exact (init m).trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hA)
        (div_nonneg hB pN.le))
    · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (by omega : N≤m)
      rw [Finset.sum_range_add]
      have rem : 0≤B*((N:ℝ)+k)⁻¹ := mul_nonneg hB (by positivity)
      rw [div_eq_mul_inv]
      linarith only [init N,segment k,rem]
  have hf := summable_of_sum_range_le nonneg all
  exact ⟨hf,le_of_tendsto hf.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall all)⟩

end MigrationGeometry.RestartDuhamel.QuarterHeat
#print axioms MigrationGeometry.RestartDuhamel.QuarterHeat.ray_bound
