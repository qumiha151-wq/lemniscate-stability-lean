import SolitonClassification.NearMinimum.EndpointFlows

/-! # Differential equations for the two limits at equal time fractions -/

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

theorem four_limits {α : Type} {l : Filter α} {f g h k : α → ℝ} {a b c d : ℝ}
    (p : Tendsto f l (𝓝 a)) (r : Tendsto g l (𝓝 b)) (s : Tendsto h l (𝓝 c))
    (u : Tendsto k l (𝓝 d)) :
    Tendsto (fun i => (![f i,g i,h i,k i] : Vector4)) l (𝓝 ![a,b,c,d]) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact p
  · exact r
  · exact s
  exact u

def linear (n β : ℝ) (y x : Vector4) : Vector4 :=
  field (y,y,x,![n,β,β*n*n,0],![0,1,0,0])

theorem Aligned.law {α : Type} {l : Filter α} {j : α → ℕ} {r : α → ℝ} {u v : Vector4}
    (p : Aligned d R w z σ q B U K)
    (i : Tendsto j l atTop)
    (h : Tendsto (fun i => (w.f (j i)).state (r i)) l (𝓝 v))
    (k : Tendsto (fun i => (z.f (j i)).state (stretch w z (j i)*r i)) l (𝓝 v))
    (m : Tendsto (fun i => start d w z (j i) (r i)) l (𝓝 u))
    (s : Tendsto (fun i => ν (r i)) l (𝓝 a))
    (t : Tendsto (fun i => ν (stretch w z (j i)*r i)) l (𝓝 a)) :
    Tendsto (fun i => field (values d w z (j i) (r i))) l (𝓝 (linear a (4*U/3) v u)) := by
  have e := p.rate.comp i
  have z := four_limits s e ((e.mul s).mul t) (p.speeds.speed.real.comp i)
  have y := four_limits (p.speeds.spin.real.comp i) (p.right.dilation.comp i)
    (p.right.rotation.comp i) (tendsto_const_nhds (x:=(0:ℝ)))
  exact (field_c.tendsto _).comp
    (h.prodMk_nhds (k.prodMk_nhds (m.prodMk_nhds (z.prodMk_nhds y))))

end Compare
end Passage

end

/-! ## Interior derivative laws for the limiting variations at each end -/

section
open Excess Spiral
namespace Passage
namespace Compare
variable {d R t u : ℕ → ℝ} {w z : Family} {σ q B K U C ε : ℝ} {φ : ℕ → ℕ}


variable {X Y : ℝ → Vector4} {x a : ℝ} {v : Vector4}

namespace Aligned
variable (p : Aligned d R w z σ q B U K)
include p

theorem front_d (f : Front d w z X) (m : 0<x) :
    HasDerivAt X (linear (ν x) (4*U/3) ![0,0,0,axial x] (X x)) x := by
  have i := Windows.inside_right p.left.long m
  have j : Tendsto Prod.fst (focus x) atTop := tendsto_fst
  have s : Tendsto Prod.snd (focus x) (𝓝 x) := tendsto_snd
  have e := j.eventually p.exact
  have k := (p.ratio.comp j).mul s
  rw [one_mul] at k
  have dνx := (dν m.le).continuousAt.tendsto
  refine Windows.Limit.pass f i ?_ (p.law j
    (Lift.center p.left j s m.le (i.mono fun _ g => g.1))
    (Lift.center p.right j k m.le (k.eventually_const_lt m |>.mono fun _ h => h.le))
    (Windows.Limit.interior f i) (dνx.comp s) (dνx.comp k))
  filter_upwards [e,i] with _ g l
  exact g.1.state l.1

theorem back_d (f : Back d w z Y) (g : Inlet q (Excess.flip σ v)) (m : x<0) :
    HasDerivAt Y (linear 0 (4*U/3) (Lift.orient (ice v x)) (Y x)) x := by
  have i := Windows.inside_left p.left.long m
  have j : Tendsto Prod.fst (focus x) atTop := tendsto_fst
  have s : Tendsto Prod.snd (focus x) (𝓝 x) := tendsto_snd
  have k := (p.ratio.comp j).mul s
  rw [one_mul] at k
  let r := fun t : ℕ × ℝ => w.duration t.1+t.2
  have a : Tendsto r (focus x) atTop := (p.left.long.comp j).atTop_add s
  have h : ∀ᶠ t in focus x, stretch w z t.1*r t=z.duration t.1+stretch w z t.1*t.2 := by
    filter_upwards [j.eventually p.left.section_data] with t e
    unfold r
    rw [mul_add]
    exact congrArg (·+_) (div_mul_cancel₀ _ e.positive.ne')
  have l := Lift.exit p.right (Lift.same_exit p.right g) j k m.le
    ((k.eventually_lt_const m).mono fun _ u => u.le)
  have b : Tendsto (fun t => stretch w z t.1*r t) (focus x) atTop :=
    ((p.right.long.comp j).atTop_add k).congr' (h.mono fun _ e => e.symm)
  refine Windows.Limit.pass f i ?_ (p.law (r:=r) j
    (Lift.exit p.left (Lift.same_exit p.left g) j s m.le (i.mono fun _ e => e.2))
    (l.congr' (h.mono fun _ e => congrArg _ e.symm)) (Windows.Limit.interior f i)
    (base_top.comp a).inv_tendsto_atTop (base_top.comp b).inv_tendsto_atTop)
  filter_upwards [j.eventually p.exact,a.eventually (eventually_ge_atTop 0)] with t e u
  exact ((e.1.state u).scomp t.2 ((hasDerivAt_id' t.2).const_add (w.duration t.1))).congr_deriv
    (one_smul _ _)

end Aligned
end Compare
end Passage

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.law
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.front_d
#print axioms ClosedSimilarity.Limits.NearMinimum.Passage.Compare.Aligned.back_d
