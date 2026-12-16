import Migration.WaveOscillator
import Migration.WaveRigidity

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

theorem full_phase {θ r : ℝ → ℝ} {P : ℝ} (hp : 0 < P)
    (h0 : θ 0 = 0) (mon : StrictMono θ) (d : ∀ x, HasDerivAt θ (r x) x)
    (per : Function.Periodic r P) : (∀ x, θ (x+P) = θ x + θ P) ∧ Function.Surjective θ := by
  have dp (x : ℝ) : HasDerivAt (fun y => θ (y+P) - θ y) 0 x := by
    have v := ((d (x+P)).comp x ((hasDerivAt_id' x).add_const P)).sub (d x)
    convert v using 1 <;> try rfl
    simp only [per x,mul_one,sub_self]
  have shift (x : ℝ) : θ (x+P) = θ x + θ P := by
    have w := is_const_of_deriv_eq_zero
      (show Differentiable ℝ (fun y => θ (y+P) - θ y) from fun z => (dp z).differentiableAt)
      (fun z => (dp z).deriv) x 0
    simp only [zero_add,h0,sub_zero] at w
    linarith
  refine ⟨shift,?_⟩
  have v (n : ℕ) (x : ℝ) : θ (x + n * P) = θ x + n * θ P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,shift,ih]
      ring
  intro y
  have pos : 0 < θ P := h0 ▸ mon hp
  obtain ⟨n,hn⟩ := exists_nat_gt (|y| / θ P)
  have b := (div_lt_iff₀ pos).mp hn
  have u := v n 0
  have l := v n (-(n * P))
  rw [neg_add_cancel,h0] at l
  rw [zero_add,h0] at u
  have h : -(n * P) ≤ n * P := neg_le_self (mul_nonneg (Nat.cast_nonneg _) hp.le)
  have c : Continuous θ := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have z : y ∈ Icc (θ (-(n * P))) (θ (n * P)) :=
    ⟨by linarith [neg_le_abs y],by linarith [le_abs_self y]⟩
  obtain ⟨w,_,e⟩ := intermediate_value_Icc h c.continuousOn z
  exact ⟨w,e⟩

namespace Sheet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I : Set ℝ} {p : Sheet I E} {t P : ℝ}

theorem periodic_speed (ht : t ∈ I) (hx : Function.Periodic (p.X t) P) :
    Function.Periodic (p.G t) P := by
  intro x
  have u := (p.dx t ht (x+P)).scomp x ((hasDerivAt_id' x).add_const P)
  have w : HasDerivAt (p.X t) (p.G t (x+P)) x := by
    convert u using 1 <;> try rfl
    · ext z
      exact (hx z).symm
    · rw [one_smul]
  exact w.unique (p.dx t ht x)

theorem expanding (ht : t ∈ I) (hv : ∀ x, p.V t x = 0) (hp : 0 < P)
    (hx : Function.Periodic (p.X t) P) (hd : Function.Periodic (p.D t) P) : 0 < p.a := by
  by_contra! le
  let w : ℝ → ℝ := fun z => ⟪p.X t z,p.W t z⟫
  have per : Function.Periodic w P := fun z => by
    unfold w W
    rw [hx z,hd z,periodic_speed ht hx z]
  have inc : StrictMono w := by
    apply strictMono_of_deriv_pos
    intro x
    have d := HasDerivAt.inner ℝ (p.dx t ht x) (p.equation t ht x)
    have h := p.positive ht x
    unfold w W
    rw [d.deriv,hv,zero_add,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr h.le))
        (mul_nonpos_of_nonpos_of_nonneg le (sq_nonneg _)))
      (mul_pos h (pow_pos (norm_pos_iff.mpr (p.regular t ht x)) 2))
  have b := inc hp
  rw [show P = 0+P by rw [zero_add],per 0] at b
  exact lt_irrefl _ b
end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.full_phase
#print axioms MigrationGeometry.Wave.Sheet.expanding
