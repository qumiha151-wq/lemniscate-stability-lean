import SolitonClassification.Spiral.ClosingBlock
import SolitonClassification.Spiral.RotatingReturn

/-! # Primitive rotating closed expanders with arbitrarily small positive rotation -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

namespace Block
variable (o : Block L A q K a b U V n)

def test (x : domain L A q a b U V) : Point :=
  ![0, offset (o.member x) (x.val 3), (o.member x).phase (x.val 3) - goal n,
    projection (o.member x) (x.val 3)]

noncomputable def system (t : Point) : Point := by
  classical
  exact if h : t ∈ domain L A q a b U V then o.test ⟨t,h⟩ else 0

theorem restrict (x : domain L A q a b U V) : o.system x.val = o.test x := by
  rw [system,dif_pos x.property]

theorem regular (i : Fin 4) :
    ContinuousOn (fun t => o.system t i) (domain L A q a b U V) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : domain L A q a b U V => o.system x.val i)
  simp_rw [o.restrict]
  have c : Continuous (fun x : domain L A q a b U V => x.val 3) :=
    (continuous_apply _).comp continuous_subtype_val
  fin_cases i
  · exact continuous_const
  · exact o.param.offset_c c (fun x => (o.signs x).clear) window
  · exact (o.param.phase c).sub continuous_const
  · exact o.param.projection_c c

theorem lower (t : Point) (h : t ∈ domain L A q a b U V)
    (i : Fin 4) (_ : i ≠ 0) (k : t i = lo A a U i) : o.system t i ≤ 0 := by
  let x : domain L A q a b U V := ⟨t,h⟩
  rw [show o.system t = o.test x from o.restrict x]
  have f := o.signs x
  fin_cases i
  · exact le_rfl
  · exact (f.negative ((o.speed x).trans k) _ (window x)).le
  · have j := (div_lt_iff₀ (pow_pos (o.member x).pos 6)).mp (f.clock _ (window x)).2
    rw [(o.radius x).trans (show x.val 2=U from k)] at j
    exact sub_nonpos.mpr (j.le.trans o.low_phase)
  · have e : x.val 3 = leftTime := k
    change projection (o.member x) (x.val 3) ≤ 0
    rw [e]
    exact f.left.le

theorem upper (t : Point) (h : t ∈ domain L A q a b U V)
    (i : Fin 4) (_ : i ≠ 0) (k : t i = hi A b V i) : 0 ≤ o.system t i := by
  let x : domain L A q a b U V := ⟨t,h⟩
  rw [show o.system t = o.test x from o.restrict x]
  have f := o.signs x
  fin_cases i
  · exact le_rfl
  · exact (f.positive ((o.speed x).trans k) _ (window x)).le
  · have j := (lt_div_iff₀ (pow_pos (o.member x).pos 6)).mp (f.clock _ (window x)).1
    rw [(o.radius x).trans (show x.val 2=V from k)] at j
    exact sub_nonneg.mpr (o.upper_phase.trans j.le)
  · have e : x.val 3 = rightTime := k
    change 0 ≤ projection (o.member x) (x.val 3)
    rw [e]
    exact f.right.le

include o in
theorem solution : ∃ x : domain L A q a b U V, ∀ i, i ≠ 0 → o.test x i = 0 := by
  obtain ⟨t,h,j⟩ := o.box.shoot o.order (0:Fin 4) rot_c (continuous_apply 0)
    rad_c o.prereq (fun _ _ k => k) (fun _ _ k => k)
    o.system (fun i _ => o.regular i) o.lower o.upper
  exact ⟨⟨t,h⟩,fun i k => by rw [← o.restrict]; exact j i k⟩

end Block

end

/-! ## Closing returns at every sufficiently large phase index -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

structure Trip (L A q K a b : ℝ) (n : ℕ) where
  arc : Arc L A q K
  t : ℝ
  window : t ∈ times
  speed : arc.speed ∈ Icc a b
  signs : FaceSigns arc a b
  projection_eq : projection arc t = 0
  offset_eq : offset arc t = 0
  phase_eq : arc.phase t = goal n

theorem Block.trip (o : Block L A q K a b U V n) : Nonempty (Trip L A q K a b n) := by
  obtain ⟨x,f⟩ := o.solution
  exact ⟨o.member x, x.val 3, Block.window x, o.speed_mem x, o.signs x,
    f 3 (by decide), f 1 (by decide), sub_eq_zero.mp (f 2 (by decide))⟩

namespace Trip
variable (d : Trip L A q K a b n)
theorem positive : 0 < d.t := lt_of_lt_of_le left_pos d.window.1

theorem inside : d.t ∈ Icc (0:ℝ) rightTime := ⟨d.positive.le,d.window.2⟩

theorem pitch (r : PitchRange q a b) : 0 < d.arc.b := by
  have h : 0 < d.arc.b*d.arc.R^2 := r.pos.trans_le d.speed.1
  exact pos_of_mul_pos_left h (sq_nonneg _)

theorem half : Half d.arc.x (d.arc.time d.t) := by
  refine ⟨(initial _ _).1,
    d.signs.clear.pin d.inside d.projection_eq d.offset_eq d.phase_eq,?_⟩
  have := d.positive
  have := d.arc.pos
  unfold Arc.time
  positivity

end Trip

theorem goal_top : Tendsto goal atTop atTop :=
  (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num) :
    (Nat.cast : ℕ → ℝ) ≤ fun n : ℕ => (n:ℝ)+1) tendsto_natCast_atTop_atTop).atTop_mul_const
      (_root_.half_pos cycle_pos)

theorem Box.trips (p : Box L A q K) (g : PitchRange q a b) :
    ∀ᶠ n : ℕ in atTop, Nonempty (Trip L A q K a b n) := by
  obtain ⟨H,j⟩ := g.uniform L A K
  have c : Tendsto (fun x : ℝ => b/x^2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop b
  obtain ⟨U,u,v,w,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop H).and ((eventually_gt_atTop (threshold L A q)).and
      (c.eventually_le_const p.allowed)))).exists
  filter_upwards [goal_top.eventually (eventually_ge_atTop (high * U^6))] with n i
  have d : Tendsto (fun x : ℝ => low*x^6) atTop atTop :=
    (tendsto_pow_atTop (by decide : 6 ≠ 0)).const_mul_atTop low_pos
  obtain ⟨V,f,e⟩ := ((eventually_ge_atTop U).and (d.eventually (eventually_ge_atTop (goal n)))).exists
  exact Block.trip ⟨p,g,u,f,h,w,fun x l => j x (v.trans l),i,e⟩

theorem parameters : ∃ L A q K a b : ℝ, Box L A q K ∧ PitchRange q a b := by
  obtain ⟨A,K,p⟩ := boxes (L:=1000) (q:=1/10^12) le_rfl (by norm_num) le_rfl
  obtain ⟨y,h,_⟩ := inlet_exists p.height p.small
  obtain ⟨a,b,g⟩ := h.bracket
  exact ⟨_,_,_,_,_,_,p,g⟩

end

/-! ## Primitive closed expanders with arbitrarily small positive rotation -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

theorem Trip.large (d : Trip L A q K a b n) (m : ℝ)
    (e : high * m^6 ≤ goal n) : m < d.arc.R := by
  have j := (div_lt_iff₀ (pow_pos d.arc.pos 6)).mp (d.signs.clock _ d.window).2
  rw [d.phase_eq] at j
  by_contra! f
  exact j.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.arc.pos.le f _)
    (low_pos.trans low_high).le).trans e)

theorem Box.small_trips (p : Box L A q K) (g : PitchRange q a b)
    {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ d : Trip L A q K a b n, 0 < d.arc.b ∧ d.arc.b < ε := by
  have c : Tendsto (fun x : ℝ => b/x^2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop b
  obtain ⟨m,j⟩ := eventually_atTop.1 (c.eventually_lt_const h)
  filter_upwards [p.trips g,goal_top.eventually
    (eventually_ge_atTop (high*(max 0 m)^6))] with n r l
  obtain ⟨d⟩ := r
  have f := d.large _ l
  exact ⟨d,d.pitch g,lt_of_le_of_lt ((le_div_iff₀ (pow_pos d.arc.pos 2)).mpr d.speed.2)
    (j d.arc.R ((le_max_right _ m).trans f.le))⟩

open ShapeMoments.Shooting (sim)

/-- A primitive smooth closed expander with genuinely nonzero and arbitrarily
small positive rotation, in the unit dilation normalization. -/
theorem rotating {ε : ℝ} (h : 0 < ε) :
    ∃ w : Profile, w.a=1 ∧ 0<w.b ∧ w.b<ε ∧ PrimitiveZero w ∧
      ∀ z r : ℂ, (sim true z r '' range w.X ∩ range w.X).Finite := by
  obtain ⟨_,_,_,_,_,_,p,g⟩ := parameters
  obtain ⟨_,d,v,l⟩ := (p.small_trips g h).exists
  obtain ⟨w,u,z,_,_,f,i⟩ := primitive_from_return d.half (Or.inr rfl) v.ne'
  exact ⟨w,u,z.symm ▸ v,z.symm ▸ l,f,i⟩

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Block.regular
#print axioms ClosedSimilarity.Limits.Spiral.Block.solution
#print axioms ClosedSimilarity.Limits.Spiral.Trip.half
#print axioms ClosedSimilarity.Limits.Spiral.Box.trips
#print axioms ClosedSimilarity.Limits.Spiral.parameters
#print axioms ClosedSimilarity.Limits.Spiral.Trip.large
#print axioms ClosedSimilarity.Limits.Spiral.Box.small_trips
#print axioms ClosedSimilarity.Limits.Spiral.rotating
