import SolitonClassification.NearMinimum.PhysicalStraightening
import SolitonClassification.Spiral.ReturnLevels

/-! # A unique transverse radial origin and the straight-line limit -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

theorem transverse (g : Vanishing P) (h : Short P Y W) :
    ∀ᶠ n in atTop, ∀ s, Mark (P n) s → 0<rate (P n) s := by
  by_contra! r
  obtain ⟨u,i,v⟩ := frequently_iff_seq_forall.mp r
  choose y k w using v
  have b : MarkedReturn (P ∘ u) Y W y := ⟨g.sub i,h.sub i,k⟩
  obtain ⟨n,m⟩ := (b.crossing.eventually_const_lt zero_lt_one).exists
  exact m.not_ge (w n)

theorem ordered_marks (k : ∀ s, Mark p s → 0<rate p s) (h : Mark p s) (g : Mark p t) :
    t≤s := by
  by_contra! b
  have c : Continuous p.orbit.G :=
    continuous_iff_continuousAt.mpr fun u => (rate_eq p u).continuousAt
  have m := pass_level (s:=s) (t:=t) (m:=0) c.continuousOn (by
    intro u r z
    exact ⟨_,k u ⟨⟨h.1.1.trans r.1,r.2.trans g.1.2⟩,z⟩,rate_eq _ _⟩) b h.2.ge
  exact g.2.not_gt m

theorem unique_mark (g : Vanishing P) (h : Short P Y W) :
    ∀ᶠ n in atTop, ∃! s, Mark (P n) s := by
  filter_upwards [exists_mark g h,transverse g h] with n a b
  obtain ⟨s,i⟩ := a
  exact ⟨s,i,fun t j => le_antisymm (ordered_marks b i j) (ordered_marks b j i)⟩

theorem by_short {Q : Profile → Prop} (g : Vanishing P)
    (u : ∀ {P Y W}, Vanishing P → Short P Y W → ∀ᶠ n in atTop, Q (P n)) :
    ∀ᶠ n in atTop, Q (P n) := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ,i,k⟩ := frequently_iff_seq_forall.mp h
  let S := P ∘ φ
  have y := ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp
    (g.high.comp i)).congr (fun n => (S n).A_sq)
  obtain ⟨j,v,Y,W,b⟩ := Profile.compact (p:=S) y
  have a : Vanishing (S ∘ j) := g.sub (i.comp v.tendsto_atTop)
  obtain ⟨n,r⟩ := (u (Y:=Y) (W:=W) a ⟨b,a.critical.leading⟩).exists
  exact k (j n) r

theorem only_mark (g : Vanishing P) : ∀ᶠ n in atTop, ∃! s, Mark (P n) s :=
  by_short (Q:=fun p => ∃! s, Mark p s) g unique_mark

end

/-! ## A uniform version of the central mark for a fixed positive excess window -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

def nearMark (p : Profile) (s ε : ℝ) :=
  ‖p.X s‖ < ε ∧ ‖jet p s‖ < ε ∧ |atSlow p s-middle|<ε ∧ |rate p s-1|<ε

theorem close (g : Vanishing P) (h : Short P Y W) (i : 0<ε) :
    ∀ᶠ n in atTop, ∀ x, Mark (P n) x → nearMark (P n) x ε := by
  by_contra c
  rw [not_eventually] at c
  push Not at c
  obtain ⟨u,j,d⟩ := frequently_iff_seq_forall.mp c
  choose y r w using d
  have a : MarkedReturn (P ∘ u) Y W y := ⟨g.sub j,h.sub j,r⟩
  obtain ⟨n,l,b,z,v⟩ := ((Metric.tendsto_nhds.mp a.position_zero ε i).and
    ((Metric.tendsto_nhds.mp a.jet_zero ε i).and ((Metric.tendsto_nhds.mp a.center_limit ε i).and
      (Metric.tendsto_nhds.mp a.crossing ε i)))).exists
  rw [dist_zero_right] at l b
  rw [Real.dist_eq] at z v
  exact w n ⟨l,b,z,v⟩

theorem location (g : Vanishing P) (i : 0<ε) :
    ∀ᶠ n in atTop, ∀ s, Mark (P n) s → nearMark (P n) s ε :=
  by_short (Q:=fun p => ∀ s, Mark p s → nearMark p s ε) g (fun a b => close a b i)

/-- Uniform for all sufficiently large profiles with a sufficiently
small positive upper bound on the absolute length excess. -/
theorem center_window (i : 0<ε) :
    ∃ η>0, ∃ R, ∀ p : Profile, R≤p.A → p.c.period-minLength*p.A≤η →
      (∃! x, x ∈ Icc (head p) (tail p) ∧ p.orbit.G x=0) ∧
      ∀ x, Mark p x → nearMark p x ε ∧ 0<rate p x := by
  apply small_excess
  intro P g
  refine (only_mark g).and ?_
  have k := by_short (Q:=fun p => ∀ s, Mark p s → 0<rate p s) g transverse
  filter_upwards [location g i,k] with n a b x h
  exact ⟨a x h,b x h⟩

end

/-! ## The center has the straight line as its local unscaled limit -/

section
open Excess Excess.Local Excess.Winding Spiral
open scoped Topology ComplexConjugate

variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
variable {x s t a b e R M ε : ℝ} {v : Vector4}

def line (s : ℝ) : Vector4 := ![0,0,0,s]

theorem line_solution : line=travel 1 0 0 := by
  apply Spiral.unique
  · intro t
    rw [hasDerivAt_pi]
    intro j
    fin_cases j <;> simp [line,driven] <;>
      first | exact hasDerivAt_const _ _ | exact hasDerivAt_id' _
  funext j
  fin_cases j <;> simp [line]

theorem recover_position (p : Profile) (s : ℝ) :
    loadVector (jet p s)*p.T s = p.D*p.X s := by
  rw [physical_load,mul_assoc,mul_comm (conj _),Complex.mul_conj',tangent_unit,
    Complex.ofReal_one,one_pow,mul_one]

namespace MarkedReturn
variable (g : MarkedReturn P Y W y)
include g

theorem line_data (s : ℝ) :
    Tendsto (fun u => jet (P u.1) (y u.1+u.2)) (focus s) (𝓝 (line s)) := by
  rw [line_solution]
  exact g.evolution g.jet_zero s

theorem line_position (s : ℝ) :
    Tendsto (fun u => (P u.1).X (y u.1+u.2)) (focus s) (𝓝 ((s:ℂ)*(-W 0))) := by
  have c : Continuous loadVector := by unfold loadVector;fun_prop
  have v := (c.tendsto _).comp (g.line_data s)
  have i := g.test.gen.comp (tendsto_fst (g:=𝓝 s))
  have m := (v.mul (g.tangent s)).div i one_ne_zero
  simp only [Function.comp_def,recover_position,show loadVector (line s)=s from by
    simp [loadVector,line],div_one] at m
  exact m.congr' ((i.eventually_ne one_ne_zero).mono fun _ h => mul_div_cancel_left₀ _ h)
end MarkedReturn

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.transverse
#print axioms ClosedSimilarity.Limits.NearMinimum.unique_mark
#print axioms ClosedSimilarity.Limits.NearMinimum.only_mark
#print axioms ClosedSimilarity.Limits.NearMinimum.location
#print axioms ClosedSimilarity.Limits.NearMinimum.center_window
#print axioms ClosedSimilarity.Limits.NearMinimum.line_solution
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.line_data
#print axioms ClosedSimilarity.Limits.NearMinimum.MarkedReturn.line_position
