import SolitonClassification.Spiral.ClosingFaces

/-! # The marked parameter block and continuity of the terminal equations -/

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

variable {X : Type} [TopologicalSpace X]
structure Param (f : X → Arc L A q K) : Prop where
  pitch : Continuous (fun x => (f x).b)
  slope : Continuous (fun x => (f x).c)
  radius : Continuous (fun x => (f x).R)

namespace Param
variable {f : X → Arc L A q K} {g : X → ℝ} (e : Param f)
include e

theorem relabel {Y : Type} [TopologicalSpace Y] {h : Y → X} (c : Continuous h) :
    Param (f ∘ h) :=
  ⟨e.pitch.comp c,e.slope.comp c,e.radius.comp c⟩

theorem slow : Continuous (fun x => (f x).slow) :=
  continuous_const.div (e.radius.pow 4) (fun x => pow_ne_zero 4 (f x).pos.ne')

theorem time (j : Continuous g) : Continuous (fun x => (f x).time (g x)) :=
  (e.radius.pow 3).mul (continuous_const.add j)

theorem read (j : Continuous g) :
    Continuous (fun x => (f x).zoom ((f x).fast (g x))) := by
  have h (x) : (f x).station ((f x).fast (g x)) = (f x).time (g x) := by
    rw [← (f x).time_eq,(f x).elapsed_fast]
  obtain ⟨u,v,p,q⟩ := four e.pitch e.slope (e.time j)
  have y (n : ℕ) : ∀ x, (f x).R^n ≠ 0 := fun x => pow_ne_zero n (f x).pos.ne'
  apply continuous_pi
  intro i
  simp_rw [Arc.zoom,h]
  fin_cases i
  · exact u.div e.radius (fun x => (f x).pos.ne')
  · exact v.div (e.radius.pow 2) (y 2)
  · exact p.neg.div (e.radius.pow 3) (y 3)
  · exact q.div (e.radius.pow 3) (y 3)

theorem k (j : Continuous g) : Continuous (fun x => (f x).motion.K (g x)) :=
  (four e.pitch e.slope (e.time j)).1.div (e.radius.pow 3)
    (fun x => pow_ne_zero 3 (f x).pos.ne')

theorem force (j : Continuous g) : Continuous (fun x => (f x).motion.F (g x)) :=
  (four e.pitch e.slope (e.time j)).2.2.1.div (e.radius.pow 3)
    (fun x => pow_ne_zero 3 (f x).pos.ne')

theorem stress (j : Continuous g) : Continuous (fun x => (f x).motion.w (g x)) := by
  simp_rw [Motion.w,← Arc.mag_fast]
  exact e.slow.mul (Frame.mag_c.comp (e.read j))

end Param

end

/-! ## Continuity of all shooting conditions on the marked parameter set -/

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

namespace Param
variable {X : Type} [TopologicalSpace X]
variable {f : X → Arc L A q K} {g : X → ℝ} (e : Param f)
include e

theorem phase (h : Continuous g) : Continuous (fun x => (f x).phase (g x)) := by
  have r := e.relabel (show Continuous (Prod.fst : X × ℝ → X) from continuous_fst)
  exact Ray.phaseRead_c (k:=fun x => (f x).motion.K) (w:=fun x => (f x).motion.w)
    (f:=fun x => (f x).motion.F) (e.radius.pow 6) (e.slow.pow 2)
    (fun x => (f x).cut_pos) (r.k continuous_snd) (r.stress continuous_snd)
    (r.force continuous_snd) h

theorem projection_c (h : Continuous g) : Continuous (fun x => projection (f x) (g x)) :=
  e.slow.mul (Frame.rad_c.comp (e.read h))

theorem offset_c (h : Continuous g)
    (l : ∀ x, Clear (f x) rightTime) (j : ∀ x, g x ∈ times) :
    Continuous (fun x => offset (f x) (g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have i : g x ∈ Icc (0:ℝ) rightTime := ⟨left_pos.le.trans (j x).1,(j x).2⟩
  change ContinuousAt (Frame.impact ∘ (fun y => (f y).zoom ((f y).fast (g y)))) x
  exact (Frame.impact_c ((l x).stress i)).comp (f:= fun y => (f y).zoom ((f y).fast (g y))) (e.read h).continuousAt

end Param

end

/-! ## A compact shooting block for rotation, departure and phase -/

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

structure Block (L A q K a b U V : ℝ) (n : ℕ) : Prop where
  box : Box L A q K
  pitch : PitchRange q a b
  one : 1 ≤ U
  span : U ≤ V
  small : b/U^2 ≤ allowance L A q
  early : threshold L A q < U
  uniform : ∀ w : Arc L A q K, U ≤ w.R → w.speed ∈ Icc a b → FaceSigns w a b
  low_phase : high*U^6 ≤ goal n
  upper_phase : goal n ≤ low*V^6

namespace Block

abbrev Point := Ray.Cube.Space (Fin 4)
def lo (A a U : ℝ) : Point := ![-A,a,U,leftTime]
def hi (A b V : ℝ) : Point := ![A,b,V,rightTime]
def rad (t : Point) : ℝ := max 1 (t 2)
def rot (t : Point) : ℝ := t 1 / rad t ^ 2
def domain (L A q a b U V : ℝ) : Set Point :=
  marked rot (fun x => x 0) rad (Icc (lo A a U) (hi A b V)) L q

theorem rad_pos (t : Point) : 0 < rad t :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)
theorem rad_c : Continuous rad := continuous_const.max (continuous_apply _)
theorem rot_c : Continuous rot :=
  (continuous_apply _).div (rad_c.pow _) (fun t => pow_ne_zero _ (rad_pos t).ne')

variable (o : Block L A q K a b U V n)
include o
theorem order : lo A a U ≤ hi A b V := by
  intro i
  fin_cases i
  · exact neg_le_self o.box.cap.le
  · exact o.pitch.gap.le
  · exact o.span
  · exact left_right.le

theorem prereq (t : Point) (h : t ∈ Icc (lo A a U) (hi A b V)) :
    |rot t| ≤ allowance L A q ∧ |t 0| ≤ A ∧ threshold L A q < rad t := by
  have j : U ≤ rad t := le_trans (h.1 2) (le_max_right _ _)
  have u : 0 < U := lt_of_lt_of_le zero_lt_one o.one
  have v : 0 < t 1 := lt_of_lt_of_le o.pitch.pos (h.1 1)
  refine ⟨?_,abs_le.mpr ⟨h.1 0,h.2 0⟩,o.early.trans_le j⟩
  rw [rot,abs_of_pos (div_pos v (pow_pos (rad_pos _) _))]
  exact (div_le_div₀ (o.pitch.pos.trans o.pitch.gap).le (h.2 1)
    (pow_pos u _) (pow_le_pow_left₀ u.le j _)).trans o.small

def member (x : domain L A q a b U V) : Arc L A q K :=
  ⟨rot x.1, x.1 0, rad x.1, o.box,
    (le_min_iff.mp (le_min_iff.mp (o.prereq x.1 x.2.1).1).1).1,
    (o.prereq x.1 x.2.1).2.1,x.2.2⟩

theorem param : Param o.member :=
  ⟨rot_c.comp continuous_subtype_val,(continuous_apply _).comp continuous_subtype_val,
    rad_c.comp continuous_subtype_val⟩

variable (x : domain L A q a b U V)
theorem speed : (o.member x).speed = x.val 1 :=
  div_mul_cancel₀ _ (pow_ne_zero _ (rad_pos _).ne')

theorem radius : (o.member x).R = x.val 2 :=
  max_eq_right (o.one.trans (x.2.1.1 2))

theorem speed_mem : (o.member x).speed ∈ Icc a b := by
  rw [o.speed]
  exact ⟨x.2.1.1 1,x.2.1.2 1⟩

theorem signs : FaceSigns (o.member x) a b :=
  o.uniform _ (by rw [o.radius]; exact x.2.1.1 2) (o.speed_mem x)

omit o in
theorem window : x.val 3 ∈ times := ⟨x.2.1.1 3,x.2.1.2 3⟩

end Block

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Param.read
#print axioms ClosedSimilarity.Limits.Spiral.Param.stress
#print axioms ClosedSimilarity.Limits.Spiral.Param.phase
#print axioms ClosedSimilarity.Limits.Spiral.Param.projection_c
#print axioms ClosedSimilarity.Limits.Spiral.Param.offset_c
#print axioms ClosedSimilarity.Limits.Spiral.Block.prereq
#print axioms ClosedSimilarity.Limits.Spiral.Block.param
#print axioms ClosedSimilarity.Limits.Spiral.Block.signs
