import SolitonClassification.NearMinimum.RadialResponse

/-! # A common scale for two radial boundary problems -/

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
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}

variable {L' θ θ' : ℝ}

variable {n : ℕ} {H D : ℝ}
/-- A common unnormalized bound for the radius ratio, pitch and the three
radial components. The independent variable of the second leg is stretched. -/
structure Charge (R : ℕ → ℝ) (w z : Family) (n : ℕ) (H : ℝ) : Prop where
  radius : |z.R n/R n-w.R n/R n|≤H
  spin : |respeed R z.b n-respeed R w.b n|≤H
  capped : Capped (jump (fun _ => 1) w z n) (envelope (w.duration n)) 0 (w.duration n) H

theorem Charge.nonneg (h : Charge R w z n H) : 0≤H :=
  (abs_nonneg _).trans h.radius

theorem Charge.mono (h : Charge R w z n H) (k : H≤D) : Charge R w z n D :=
  ⟨h.radius.trans k,h.spin.trans k,fun _ i => (h.capped _ i).trans
    (mul_le_mul_of_nonneg_right k (envelope_pos i).le)⟩

def cost (R : ℕ → ℝ) (w z : Family) (n : ℕ) := sInf {H | Charge R w z n H}

theorem minimum (l : Section (w.f n) (w.a n) (w.b n) (w.duration n) σ q)
    (r : Section (z.f n) (z.a n) (z.b n) (z.duration n) σ q) (R : ℕ → ℝ) :
    IsLeast {H | Charge R w z n H} (cost R w z n) := by
  have p : Equations (w.f n) (z.f n) (stretch w z n) 1 (w.a n) (w.b n) (z.a n) (z.b n) :=
    ⟨l.toFlow,r.toFlow,div_pos r.positive l.positive⟩
  have c : ContinuousOn (jump (fun _ => 1) w z n).size (Icc 0 (w.duration n)) := by
    intro x i
    exact ((((p.dk i.1).continuousAt.pow 2).add ((p.dv i.1).continuousAt.pow 2)).add
      ((p.dF i.1).continuousAt.pow 2)).continuousWithinAt
  obtain ⟨C,_,b,t,j,e⟩ := (weight le_rfl _).maximum l.positive.le c
  let a := |z.R n/R n-w.R n/R n|
  let g := |respeed R z.b n-respeed R w.b n|
  let h := max (max a g) C
  have m : IsLeast {H | Charge R w z n H} h := by
    refine ⟨⟨(le_max_left a g).trans (le_max_left _ _),(le_max_right a g).trans
      (le_max_left _ _),fun _ i => (b _ i).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (envelope_pos i).le)⟩,?_⟩
    intro K o
    change Charge R w z n K at o
    exact max_le (max_le o.radius o.spin)
      ((mul_le_mul_iff_left₀ (envelope_pos j)).mp (e.symm.le.trans (o.capped t j)))
  rw [cost,m.csInf_eq]
  exact m

def Same (w z : Family) (n : ℕ) := w.a n=z.a n ∧ w.b n=z.b n ∧ w.initial n=z.initial n

theorem Charge.zero (u : Charge R w z n 0) (p : 0<R n)
    (a : 0<w.a n) (b : 0<z.a n) (f : w.a n^2+w.b n^2=1) (g : z.a n^2+z.b n^2=1)
    (l : Section (w.f n) (w.a n) (w.b n) (w.duration n) σ q)
    (r : Section (z.f n) (z.a n) (z.b n) (z.duration n) σ q) : Same w z n := by
  have y := sub_eq_zero.mp (abs_nonpos_iff.mp u.spin)
  have j : w.b n=z.b n := mul_right_cancel₀ (Real.rpow_pos_of_pos p _).ne' y.symm
  rw [j] at f
  refine ⟨by nlinarith only [a,b,f,g],j,?_⟩
  obtain ⟨x,k,v⟩ := u.capped.components (left_mem_Icc.mpr l.positive.le)
  simp only [jump,gap,mul_zero,div_one,zero_mul,abs_nonpos_iff,sub_eq_zero] at x k v
  simp [Family.initial,Leg.jet,x,k,v,l.zero,r.zero]

end Compare
end Passage

end

/-! ## Rescaling the three radial components by the common maximum -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}

variable {L' θ θ' : ℝ}

variable {n : ℕ} {H D : ℝ}
theorem magnitude (i : 0<d n) (x : ℝ) :
    √((jump d w z n).size x)=√((jump (fun _ => 1) w z n).size x)/d n := by
  have g : (jump d w z n).size x=(jump (fun _ => 1) w z n).size x/d n^2 := by
    simp only [Leg.size,jump,gap,div_one,div_pow]
    ring
  rw [g,Real.sqrt_div (Leg.size_nn _ _),Real.sqrt_sq i.le]

theorem bound_iff (i : 0<d n) :
    Charge R w z n (H*d n) ↔
      |(z.R n/R n-w.R n/R n)/d n|≤H ∧
      |(respeed R z.b n-respeed R w.b n)/d n|≤H ∧
      Capped (jump d w z n) (envelope (w.duration n)) 0 (w.duration n) H := by
  simp only [Capped,magnitude i,abs_div,abs_of_pos i,div_le_iff₀ i]
  constructor
  · intro h
    exact ⟨h.radius,h.spin,fun x j => (h.capped _ j).trans_eq (mul_right_comm _ _ _)⟩
  rintro ⟨a,b,c⟩
  exact ⟨a,b,fun x j => (c _ j).trans_eq (mul_right_comm _ _ _)⟩

def distance (R : ℕ → ℝ) (w z w' z' : Family) (n : ℕ) :=
  max (cost R w z n) (cost R w' z' n)

structure Maximal (d R : ℕ → ℝ) (w z w' z' : Family) : Prop where
  positive : ∀ᶠ n in atTop, 0<d n
  plus : ∀ᶠ n in atTop, Charge R w z n (d n)
  minus : ∀ᶠ n in atTop, Charge R w' z' n (d n)
  active : ∀ᶠ n in atTop, ¬(Below d R w z n ∧ Below d R w' z' n)

end Compare
end Passage

end

/-! ## Distinct center jets give a strictly positive normalization -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

variable {w' z' : Family} {τ V L : ℝ}

variable {L' θ θ' : ℝ}

variable {n : ℕ} {H D : ℝ}
/-- Radial data which are already necessary for a single candidate. -/
structure Config (R : ℕ → ℝ) (w : Family) (σ q B : ℝ) : Prop extends Depart w σ q B where
  star : Tendsto R atTop atTop
  ratio : Tendsto (fun n => w.R n/R n) atTop (𝓝 1)
  pitch : Tendsto (respeed R w.b) atTop (𝓝 B)
  unit : ∀ᶠ n in atTop, w.a n^2+w.b n^2=1

structure Twins (R : ℕ → ℝ) (w w' : Family) (σ τ q B : ℝ) : Prop where
  plus : Config R w σ q B
  minus : Config R w' τ q B
  gluing : Matches w w'
  common : w.b=w'.b

theorem Config.sub (p : Config R w σ q B) (i : Tendsto φ atTop atTop) :
    Config (R ∘ φ) (w.sub φ) σ q B :=
  ⟨p.toDepart.sub i,p.star.comp i,p.ratio.comp i,p.pitch.comp i,i.eventually p.unit⟩

theorem Twins.sub (p : Twins R w w' σ τ q B) (i : Tendsto φ atTop atTop) :
    Twins (R ∘ φ) (w.sub φ) (w'.sub φ) σ τ q B :=
  ⟨p.plus.sub i,p.minus.sub i,p.gluing.sub i,congrArg (· ∘ φ) p.common⟩

theorem Config.minimum (f : Config R w σ q B) (g : Config R z σ q B) :
    ∀ᶠ n in atTop, IsLeast {H | Charge R w z n H} (cost R w z n) := by
  filter_upwards [f.section_data,g.section_data] with _ a b
  exact Compare.minimum a b R

theorem Config.positive (f : Config R w σ q B) (g : Config R z σ q B)
    (h : ∀ᶠ n in atTop, ¬Same w z n) :
    ∀ᶠ n in atTop, 0<cost R w z n := by
  filter_upwards [f.minimum g,f.section_data,g.section_data,f.star.eventually
    (eventually_gt_atTop 0),f.dilation.eventually_const_lt zero_lt_one,
    g.dilation.eventually_const_lt zero_lt_one,f.unit,g.unit,h] with n m a b i y v l k e
  have u : Charge R w z n (cost R w z n) := m.1
  refine u.nonneg.lt_of_ne fun j => ?_
  rw [←j] at u
  exact e (u.zero i y v l k a b)

theorem Twins.maximal (f : Twins R w w' σ τ q B) (g : Twins R z z' σ τ q B)
    (h : ∀ᶠ n in atTop, ¬Same w z n) :
    Maximal (distance R w z w' z') R w z w' z' := by
  have x := f.plus.positive g.plus h
  have p : ∀ᶠ n in atTop, 0<distance R w z w' z' n :=
    x.mono fun _ i => i.trans_le (le_max_left _ _)
  have a := f.plus.minimum g.plus
  have b := f.minus.minimum g.minus
  refine ⟨p,a.mono (fun _ k => Charge.mono k.1 (le_max_left _ _)),
    b.mono (fun _ k => Charge.mono k.1 (le_max_right _ _)),?_⟩
  filter_upwards [a,b,p] with n u v i k
  have e := u.2 ((bound_iff i).mpr k.1)
  have l := v.2 ((bound_iff i).mpr k.2)
  have m : distance R w z w' z' n≤1/2*distance R w z w' z' n := max_le e l
  linarith only [m,i]

end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.minimum
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Charge.zero
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.bound_iff
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Config.positive
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Twins.maximal
