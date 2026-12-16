import Migration.WaveCircle

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
namespace MigrationGeometry.Wave
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An ellipse with its covering. The derivative with respect
    to the geometric angle never vanishes. -/
def Ellipse (f : ℝ → E) (r : ℝ → ℝ) (P : ℝ) : Prop :=
  ∃ (A B : E) (θ : ℝ → ℝ), θ 0 = 0 ∧ StrictMono θ ∧ Function.Surjective θ ∧
    (∀ x, HasDerivAt θ (r x) x) ∧ (∀ x, θ (x+P) = θ x + θ P) ∧
    (∀ u, -(Real.sin u) • A + Real.cos u • B ≠ 0) ∧
    ∀ x, f x = Real.cos (θ x) • A + Real.sin (θ x) • B

namespace Sheet
variable {I : Set ℝ} {p : Sheet I E} {t P : ℝ} {e : ℝ → ℝ → ℝ}

theorem ellipse (ht : t ∈ I) (g : p.Regular e) (hv : ∀ x, p.V t x = 0)
    (hp : 0 < P) (hx : Function.Periodic (p.X t) P) (hd : Function.Periodic (p.D t) P) :
    Ellipse (p.X t) (fun x => √p.a / p.D t x) P := by
  have h := expanding ht hv hp hx hd
  have hs := Real.sqrt_pos.mpr h
  let r := fun x => √p.a / p.D t x
  have cont : Continuous (p.D t) := continuous_iff_continuousAt.mpr
    fun z => (g.grad t ht z).continuousAt
  have c : Continuous r := continuous_const.div cont (fun z => (p.positive ht z).ne')
  obtain ⟨θ,h0,mon,d⟩ := coordinate c (fun z => div_pos hs (p.positive ht z))
  obtain ⟨period,onto⟩ := full_phase hp h0 mon d (fun z => by unfold r; rw [hd z])
  let U := fun z => (√p.a)⁻¹ • p.W t z
  have xdir (z : ℝ) : HasDerivAt (p.X t) (r z • U z) z := by
    have hz := (p.positive ht z).ne'
    have k : (√p.a / p.D t z) * ((√p.a)⁻¹ * p.D t z) = 1 := by field_simp
    unfold r U W
    rw [smul_smul ((√p.a)⁻¹),smul_smul,k,one_smul]
    exact p.dx t ht z
  have udir (z : ℝ) : HasDerivAt U ((-r z) • p.X t z) z := by
    have w := (p.equation t ht z).const_smul ((√p.a)⁻¹)
    rw [hv,zero_add,smul_smul,smul_smul] at w
    have hz := (p.positive ht z).ne'
    have k : (√p.a)⁻¹ * (-(p.D t z)⁻¹ * p.a) = -r z := by
      unfold r
      field_simp
      nlinarith [Real.sq_sqrt h.le]
    rw [mul_assoc,k] at w
    exact w
  have sol := oscillator h0 d xdir udir
  refine ⟨p.X t 0,U 0,θ,h0,mon,onto,d,period,?_,fun x => (sol x).1⟩
  intro u
  obtain ⟨x,rfl⟩ := onto u
  rw [← (sol x).2]
  exact smul_ne_zero (inv_ne_zero hs.ne')
    (smul_ne_zero (p.positive ht x).ne' (p.regular t ht x))

/-- Equality in the upper envelope at two different times
    forces a stationary ellipse throughout the interval. -/
theorem equality_case {a b C y : ℝ} (h : a < b) (hi : Icc a b ⊆ I)
    (g : p.Regular e) (hp : 0 < P)
    (hx : ∀ r ∈ Icc a b, Function.Periodic (p.X r) P)
    (hd : ∀ r ∈ Icc a b, Function.Periodic (p.D r) P)
    (bd : ∀ x, p.R a x ≤ C) (hit : C ≤ p.R b y) :
    0 < p.a ∧ Ellipse (p.X a) (fun x => √p.a / p.D a x) P ∧
      ∀ t ∈ Icc a b, p.X t = p.X a ∧ ∀ z, p.V t z = 0 := by
  have per (s : ℝ) (hs : s ∈ Icc a b) : Function.Periodic (p.R s) P := by
    intro z
    unfold R W
    rw [hx s hs z,hd s hs z,periodic_speed (hi hs) (hx s hs) z]
  have f := static h hi g hp per bd hit
  have ha := left_mem_Icc.mpr h.le
  exact ⟨expanding (hi ha) (f a ha).2 hp (hx a ha) (hd a ha),
    ellipse (hi ha) g (f a ha).2 hp (hx a ha) (hd a ha),f⟩

end Sheet

end MigrationGeometry.Wave
#print axioms MigrationGeometry.Wave.Sheet.ellipse
#print axioms MigrationGeometry.Wave.Sheet.equality_case
