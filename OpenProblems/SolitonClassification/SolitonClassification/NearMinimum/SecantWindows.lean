import SolitonClassification.NearMinimum.MovingIntervals

/-! # The radial secants are compact at both ends -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Spiral
namespace Passage

/-- Here the third component is the signed normal load itself. -/
def Leg.state (f : Leg) (t : ℝ) : Vector4 := ![f.k t,f.v t,f.F t,f.G t]

namespace Compare

abbrev Inputs := Vector4 × Vector4 × Vector4 × Vector4 × Vector4

def field (p : Inputs) : Vector4 :=
  let f := p.1
  let g := p.2.1
  let z := p.2.2.1
  let u := p.2.2.2.1
  let y := p.2.2.2.2
  ![z 1-u 0*z 0/3+u 1*g 1-u 2*g 0/3,
    z 2-cubic (f 0) (g 0)*z 0-2*u 0*z 1/3+u 1*(g 2-g 0^3/2)-2*u 2*g 1/3,
    f 3*z 0+z 3*g 0-u 0*(z 2+y 0)+u 1*g 3*g 0-u 2*(g 2+y 2),
    u 0*(u 3-z 3)-f 2*z 0-g 0*z 2-u 1*g 0*g 2+u 2*(y 1-g 3)]

theorem field_c : Continuous field := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [field,cubic] <;> fun_prop

def inputs (f g : Leg) (l d a b A B t : ℝ) : Inputs :=
  (f.state t,g.state (l*t),(gap f g l d).state t,
    ![ν t,speed l d,diff l d t,(A-a)/d],![(B-b)/d,A,B,0])

variable {f g : Leg} {l d a b A B t : ℝ}

theorem Equations.state (h : Equations f g l d a b A B) (i : 0≤t) :
    HasDerivAt (gap f g l d).state (field (inputs f g l d a b A B t)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases j
  · exact h.dk i
  · exact h.dv i
  · exact h.dF i
  exact h.dG i

end Compare
end Passage

end

/-! ## Uniform bounds for the three input jets -/

section
open Excess Spiral
namespace Passage

namespace Compare
theorem vector_bound {x y z w C : ℝ} (a : |x|≤C) (b : |y|≤C) (c : |z|≤C)
    (d : |w|≤C) : ‖(![x,y,z,w] : Vector4)‖≤C := by
  apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans a)).mpr
  intro i
  fin_cases i <;> simp [a,b,c,d]

variable {f g : Leg} {l d a b A B t r q h C : ℝ}

theorem small_state (w : Small f r (2*q)) (k : q<ρ) (j : t∈Icc 0 r) :
    ‖f.state t‖≤2 := by
  obtain ⟨u,v,z⟩ := fixed_small w k j
  have m := (w _ j).2.1.trans (small_level k)
  exact vector_bound (by linarith only [u]) (by linarith only [m]) (by linarith only [v]) z

theorem cap_state (w : Capped f (envelope r) 0 r 1) (j : t∈Icc 0 r)
    (x : |f.G t|≤C) (y : 2≤C) : ‖f.state t‖≤C := by
  obtain ⟨a,b,c⟩ := w.components j
  have z : 1*envelope r t≤C := by rw [one_mul];exact (envelope_le j).trans y
  exact vector_bound (a.trans z) (b.trans z) (c.trans z) x

theorem fallback (g : 0<l) (p : 0≤t) : |diff l d t|≤|speed l d| := by
  have a := mul_nonneg g.le p
  rw [diff,abs_mul,abs_mul,abs_of_pos (positive p),abs_of_pos (positive a)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (positive p).le)
    (at_most a)).trans (mul_le_of_le_one_right (abs_nonneg _) (at_most p))

end Compare
end Passage

end

/-! ## Compactness of the jet differences up to either end -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


def values (d : ℕ → ℝ) (w z : Family) (n : ℕ) (x : ℝ) :=
  inputs (w.f n) (z.f n) (stretch w z n) (d n) (w.a n) (w.b n) (z.a n) (z.b n) x

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem inputs_bound :
    ∃ C>0, ∀ᶠ n in atTop, ∀ x∈Icc 0 (w.duration n), ‖values d w z n x‖≤C := by
  obtain ⟨H,_,h⟩ := p.axial_bound
  obtain ⟨L,_,l⟩ := p.data
  let V := max 2 (max H L)
  have r : 2≤V := le_max_left _ _
  have i : H≤V := (le_max_left _ _).trans (le_max_right _ _)
  have j : L≤V := (le_max_right _ _).trans (le_max_right _ _)
  have a : |(0:ℝ)| < V := by rw [abs_zero];linarith only [r]
  refine ⟨V,by linarith only [r],?_⟩
  filter_upwards [h,l,p.left.section_data,p.right.section_data,
    p.speeds.speed.real.abs.eventually_lt_const a,
    p.speeds.spin.real.abs.eventually_lt_const a,
    p.speeds.spin.right.abs.eventually_lt_const a] with n b m f g k v y t c
  have e := m.stretch.trans j
  simp only [values,inputs,Prod.norm_def,max_le_iff]
  exact ⟨(small_state f.small p.left.small.2 c).trans r,
    (small_state g.small p.right.small.2 (carries f.positive m.pos.le c)).trans r,
    cap_state m.gap_bound c ((b t c).trans i) r,
    vector_bound (by rw [abs_of_pos (positive c.1)];linarith only [at_most c.1,r]) e
      ((fallback m.pos c.1).trans e) k.le,
    vector_bound v.le (m.second_a.trans r) y.le a.le⟩

theorem regular :
    ∃ C>0, ∀ᶠ n in atTop, Windows.Regular (jump d w z n).state 0 (w.duration n) C := by
  obtain ⟨H,a,h⟩ := p.inputs_bound
  obtain ⟨L,m⟩ := (isCompact_closedBall (0 : Inputs) H).exists_bound_of_continuousOn
    field_c.continuousOn
  refine ⟨max H L,a.trans_le (le_max_left _ _),?_⟩
  filter_upwards [p.exact,p.left.section_data,h] with n e g b
  refine ⟨g.positive.le,?_,?_⟩
  · intro x i
    have u := b x i
    simp only [values,inputs,Prod.norm_def,max_le_iff] at u
    exact u.2.2.1.trans (le_max_left _ _)
  intro x i
  exact ⟨_,e.1.state i.1,(m (values d w z n x) (by simpa using b x i)).trans
    (le_max_right _ _)⟩

end Aligned
end Compare
end Passage

end

/-! ## Joint compactness on the two moving time windows -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}

def start (d : ℕ → ℝ) (w z : Family) (n : ℕ) := (jump d w z n).state
def finish (d : ℕ → ℝ) (w z : Family) (n : ℕ) (x : ℝ) :=
  start d w z n (w.duration n+x)

def Front (d : ℕ → ℝ) (w z : Family) (x : ℝ → Vector4) :=
  Windows.Limit (start d w z) (fun _ => 0) w.duration x
def Back (d : ℕ → ℝ) (w z : Family) (x : ℝ → Vector4) :=
  Windows.Limit (finish d w z) (fun n => -w.duration n) (fun _ => 0) x

structure Pair (d : ℕ → ℝ) (w z : Family) (x y : ℝ → Vector4) : Prop where
  first : Front d w z x
  last : Back d w z y

theorem Pair.sub {x y} (h : Pair d w z x y) (k : Tendsto φ atTop atTop) :
    Pair (d ∘ φ) (w.sub φ) (z.sub φ) x y :=
  ⟨Windows.Limit.sub h.first k,Windows.Limit.sub h.last k⟩

theorem Aligned.extract (p : Aligned d R w z σ q B U K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x y, Pair (d ∘ φ) (w.sub φ) (z.sub φ) x y := by
  obtain ⟨C,a,g⟩ := p.regular
  obtain ⟨j,h,x,u⟩ := Windows.extract (F:=start d w z) (A:=fun _ => 0) (B:=w.duration) a g
  obtain ⟨k,i,y,v⟩ := Windows.extract (F:=finish d w z ∘ j) (A:=fun n => -w.duration (j n))
    (B:=fun _ => 0) a (h.tendsto_atTop.eventually (g.mono fun _ m => m.shift))
  exact ⟨_,h.comp i,x,y,u.sub i.tendsto_atTop,v⟩

end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Equations.state
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.cap_state
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.inputs_bound
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.regular
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.extract
