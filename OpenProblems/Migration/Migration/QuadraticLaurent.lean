import Migration.QuarterKernelMoments

/-! Elementary estimates for quadratic Laurent certificates. -/

noncomputable section
namespace MigrationGeometry.RestartDuhamel.Laurent
set_option maxHeartbeats 800000

theorem twist_apply (σ : ℤ → ℂ) (p : Series) (k : ℤ×ℤ) :
    twist σ p k = σ k.2 * p k := by
  induction p using Finsupp.induction with
  | zero => simp [twist]
  | single_add l z p _ _ ih =>
    rw [twist_add,twist_single,Finsupp.add_apply,Finsupp.add_apply,ih,mul_add]
    by_cases e : l=k <;> simp [e]

theorem mass_primitive (p : Series) : mass (primitive p) ≤ mass p := by
  have sub : (primitive p).support ⊆ p.support := by
    intro k
    contrapose!
    simp only [Finsupp.notMem_support_iff,primitive,twist_apply]
    intro e
    simp [e]
  unfold mass
  rw [Finsupp.sum_of_support_subset _ sub _ (by simp)]
  apply Finset.sum_le_sum
  intro k _
  rw [primitive,twist_apply,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (primitiveSmall _)

theorem mass_sub (p q : Series) : mass (p-q) ≤ mass p + mass q := by
  have r : mass (-q) = mass q := by simp [mass,Finsupp.sum]
  rw [sub_eq_add_neg]
  exact (mass_add p (-q)).trans_eq (by rw [r])

theorem scale_sub (a : ℂ) (p q : Series) :
    scale a (p-q) = scale a p - scale a q := by
  ext k
  simp [scale,twist_apply,mul_sub]

theorem convolve_comm (p q : Series) : convolve p q = convolve q p := by
  unfold convolve Finsupp.sum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    dsimp only
    rw [add_comm l k,mul_comm]

theorem convolve_left_sub (p q r : Series) :
    convolve (p-q) r = convolve p r - convolve q r := by
  rw [eq_sub_iff_add_eq,←convolve_left_add,sub_add_cancel]

theorem convolve_right_sub (p q r : Series) :
    convolve p (q-r) = convolve p q - convolve p r := by
  rw [convolve_comm,convolve_left_sub,convolve_comm q,convolve_comm r]

theorem square_diff (p q : Series) :
    convolve p p - convolve q q =
      convolve (p-q) p + convolve (p-q) q := by
  rw [convolve_left_sub,convolve_left_sub,convolve_comm q p]
  abel

theorem primitive_cancel (a q m : Series) (mean : Box 10 0 m)
    (zero : ∀j : ℤ, q (j,0)=0) :
    primitive (a-m-dx q) = primitive a - q := by
  apply Finsupp.ext
  rintro ⟨j,n⟩
  have hm : primitiveSymbol n * m (j,n) = 0 := by
    by_cases e : (j,n) ∈ m.support
    · have z : n=0 := abs_nonpos_iff.mp (mean _ e).2
      simp [z,primitiveSymbol]
    · simp [Finsupp.notMem_support_iff.mp e]
  have hd : primitiveSymbol n * (Complex.I*(n:ℂ) * q (j,n)) = q (j,n) := by
    by_cases hn : n=0
    · simp [hn,zero]
    have hC : (n:ℂ)≠0 := by exact_mod_cast hn
    have one : Complex.I*(n:ℂ)*primitiveSymbol n=1 := by
      unfold primitiveSymbol
      push_cast
      field_simp [hC]
      linear_combination -Complex.I_sq
    rw [←mul_assoc,mul_comm (primitiveSymbol _),one,one_mul]
  simp only [primitive,dx,twist_apply,Finsupp.sub_apply,mul_sub,hm,hd,sub_zero]

theorem bound_by_energy {p : Series} (hp : Box 20 10800 p)
    {B : ℝ} (hb : 0≤B) (he : squareMass p ≤ B^2/1000000) : mass p ≤ B := by
  have hc : (p.support.card:ℝ) ≤ 1000000 := by
    exact_mod_cast hp.card.trans (by decide)
  have e : (mass p)^2 ≤ (p.support.card:ℝ)*squareMass p :=
    by simpa [mass,squareMass,Finsupp.sum] using
      Finset.sum_mul_sq_le_sq_mul_sq p.support (fun _ => (1:ℝ)) (fun k => ‖p k‖)
  apply le_of_sq_le_sq _ hb
  exact e.trans ((mul_le_mul hc he (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (by norm_num)).trans_eq (by ring))

end MigrationGeometry.RestartDuhamel.Laurent
#print axioms MigrationGeometry.RestartDuhamel.Laurent.primitive_cancel
#print axioms MigrationGeometry.RestartDuhamel.Laurent.bound_by_energy
