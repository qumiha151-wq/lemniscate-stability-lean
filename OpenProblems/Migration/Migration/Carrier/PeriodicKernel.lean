import Migration.Carrier.JacobiKernel

/-! # Only translations survive one period and no other Floquet multiplier occurs -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
variable {a b c d x y f g : ℝ → ℝ} {s t : ℝ}

def translate (U V s : ℝ) := -ty s*U + tx s*V

theorem translate_period (U V : ℝ) : Function.Periodic (translate U V) (2*π) :=
  fun s => by simp only [translate,tx_period s,ty_period s]

theorem unique_translate {U V W Z : ℝ} (h : translate U V = translate W Z) :
    U = W ∧ V = Z := by
  have a := congrFun h 0
  simp [translate,ty,tx,stress_pos.ne'] at a
  have b := congrFun h (π/2)
  have c : 0 < tx (π/2) := div_pos
    (sq_pos_of_pos (k_first ⟨half_pos pi_pos,half_lt_self pi_pos⟩)) (mul_pos two_pos stress_pos)
  simp only [translate,a,add_right_inj] at b
  exact ⟨a,mul_left_cancel₀ c.ne' b⟩

theorem mode_shift (A B U V s : ℝ) :
    mode A B U V (s+2*π) - mode A B U V s = step * translate A B s := by
  simp only [mode,Chart.v,tx_period s,ty_period s,X_step,Y_period s,translate]
  ring

theorem parameters {A B U V E F G H : ℝ}
    (h : mode A B U V = mode E F G H) : A = E ∧ B = F ∧ U = G ∧ V = H := by
  have d : translate A B = translate E F := by
    funext s
    apply mul_left_cancel₀ step_pos.ne'
    rw [← mode_shift A B U V,← mode_shift E F G H,h]
  obtain ⟨rfl,rfl⟩ := unique_translate d
  refine ⟨rfl,rfl,unique_translate ?_⟩
  funext s
  have k := congrFun h s
  simp only [mode,Chart.v] at k
  unfold translate
  linear_combination k

theorem periodic_null :
    (Null f ∧ Function.Periodic f (2*π)) ↔ ∃ U V, f = translate U V := by
  constructor
  · rintro ⟨v,q⟩
    obtain ⟨A,B,U,V,rfl⟩ := null_iff.mp v
    have d : translate A B = translate 0 0 := by
      funext s
      apply mul_left_cancel₀ step_pos.ne'
      rw [← mode_shift A B U V,q s,sub_self]
      simp [translate]
    obtain ⟨rfl,rfl⟩ := unique_translate d
    exact ⟨U,V,by ext; simp [translate,mode,Chart.v]⟩
  rintro ⟨U,V,rfl⟩
  exact ⟨null_iff.mpr ⟨0,0,U,V,by ext; simp [translate,mode,Chart.v]⟩,translate_period U V⟩

theorem Null.second_difference (h : Null f) (s : ℝ) :
    f (s+2*π+2*π) - f (s+2*π) = f (s+2*π) - f s := by
  obtain ⟨A,B,U,V,rfl⟩ := null_iff.mp h
  rw [mode_shift A B U V (s+2*π),mode_shift,translate_period A B s]

theorem floquet {F : ℝ → ℂ} {μ : ℂ} (h : Null (fun s => (F s).re))
    (v : Null (fun s => (F s).im)) (r : ∀ s, F (s+2*π) = μ*F s) (q : μ ≠ 1) :
    F = 0 := by
  funext s
  have z : F (s+2*π+2*π) - F (s+2*π) = F (s+2*π) - F s :=
    Complex.ext (h.second_difference s) (v.second_difference s)
  rw [r,r] at z
  exact (mul_eq_zero.mp (show (μ-1)^2*F s = 0 by linear_combination z)).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr q))

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.parameters
#print axioms MigrationGeometry.Carrier.periodic_null
#print axioms MigrationGeometry.Carrier.floquet
