import Migration.Carrier.LongPeriod.ResidueSolution

/-! # The continuous path estimate and compatibility after physical restriction -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace LongPeriod
open Frequency Evolution
variable {N r m l q : ℤ} {j k : ℕ}
variable {A B d a b σ : ℝ} {c : ℝ × ℝ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scale a b E}
  (h : Rate c A B d) (g : Clock A B a b σ) (T : Times S)
variable (D : JacobiBasis (waveNo N r))
  [CompleteSpace E] {f : ℤ → E} {C L H : ℝ}

theorem trace (p : 0 < N) (u : |waveNo N r| ≤ 1) {f : ℤ → Data a b}
    (s : OrderSum wt j f) (v : Frozen.Joint D h g (j+4) j L H) :
    orderNorm (weight N) j (field h g D (massScale a b) f) ≤
      2^j * H * orderNorm wt j f := by
  obtain ⟨l,e⟩ := lift_bound s (j+4)
  obtain ⟨_,t,w⟩ := v.integral l
  have i := (line_estimate p u t (Nat.le_add_right j 4) le_rfl).2
  rw [e] at w
  rw [mul_assoc]
  exact i.trans (mul_le_mul_of_nonneg_left w (by positivity))

theorem agreement {f : ℤ → Paths a b} (s : OrderSum wt j f)
    (v : Frozen.Joint D h g (j+4) j L H) :
    field h g D (supScale a b) f = field h g D (massScale a b) (incl a b ∘ f) ∧
    incl a b ∘ speed h g D (supScale a b) f = speed h g D (massScale a b) (incl a b ∘ f) := by
  have l := (lift_bound s (j+4)).1
  have eq : (fun n => incl a b ∘ lift f n) = lift (incl a b ∘ f) := by
    funext m i
    simp only [Function.comp_apply,lift]
    split
    · rfl
    exact map_zero _
  obtain ⟨p,q⟩ := v.common l
  rw [eq] at p q
  unfold field speed
  rw [p,← q]
  exact ⟨rfl,funext fun i => line_map N r (v.uniform l).temporal (incl a b) i⟩

end LongPeriod

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.LongPeriod.trace
#print axioms MigrationGeometry.Carrier.LongPeriod.agreement
