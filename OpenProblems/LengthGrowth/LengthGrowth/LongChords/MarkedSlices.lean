import LengthGrowth.LongChords.PhaseAverages

/-! # Uniform parameters and exact reconstruction of the marks -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar Oscillation.Rotor.Modes
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks


variable {H₂ : ℝ → PhasePoint → ℝ} {H₃ : ℕ → ℝ → PhasePoint → ℝ}


abbrev Input := (ℝ × PhasePoint) × ℝ × ℝ × ℝ
def plug (L : Input → ℝ) (f g q : ℝ → ℝ) (x : ℝ) (z : PhasePoint) :=
  L ((x,z),f x,g x,q x)

variable {L : Input → ℝ} {ar br cr : ℕ → ℝ → ℝ}

theorem plug_ct (h : Continuous L) (a : Continuous f) (b : Continuous g) (c : Continuous q) :
    Continuous (Function.uncurry (plug L f g q)) :=
  h.comp (continuous_id.prodMk ((a.comp continuous_fst).prodMk
    ((b.comp continuous_fst).prodMk (c.comp continuous_fst))))

def slab := (Icc (0:ℝ) 1) ×ˢ orbitSet
theorem read_slow (a : Slow ar f) {z : ℝ × PhasePoint} :
    Tendsto (fun v : ℕ × ℝ × PhasePoint => ar v.1 v.2.1) (atTop ×ˢ 𝓝[slab] z) (𝓝 (f z.1)) := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[slab] z
  have d : Tendsto Prod.snd l (𝓝 z) := tendsto_snd.mono_right nhdsWithin_le_nhds
  have p := (a.lim.tendsto _).comp d.fst_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have j : Tendsto Prod.fst l atTop := tendsto_fst
  have e : Tendsto Prod.snd l (𝓝[slab] z) := tendsto_snd
  filter_upwards [j.eventually (Metric.tendstoUniformlyOn_iff.mp a.uniform _ (half_pos i)),
    e.eventually self_mem_nhdsWithin,Metric.tendsto_nhds.mp p _ (half_pos i)] with v u y k
  have b := u v.2.1 y.1
  rw [dist_comm] at b
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add b k).trans_eq (add_halves ε))

theorem simultaneous (h : Continuous L) (a : Slow ar f) (b : Slow br g) (c : Slow cr q) :
    TendstoUniformlyOn (fun n => Function.uncurry (plug L (ar n) (br n) (cr n)))
      (Function.uncurry (plug L f g q)) atTop slab := by
  have k : IsCompact slab := isCompact_Icc.prod compact
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact k).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z _
  have d : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[slab] z) (𝓝 z) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have i := ((plug_ct h a.lim b.lim c.lim).tendsto z).comp d
  have j := (h.tendsto _).comp (d.prodMk_nhds
    ((read_slow a).prodMk_nhds ((read_slow b).prodMk_nhds (read_slow c))))
  exact (i.prodMk_nhds j).mono_right (nhds_le_uniformity _)

end Marks

end Balance
end Material
end Recovery

end

/-! ## Averaging the three slowly varying coefficients -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar Oscillation.Rotor.Modes
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks


variable {H₂ : ℝ → PhasePoint → ℝ} {H₃ : ℕ → ℝ → PhasePoint → ℝ}


theorem paired_integral (v : Slices w m R₀) (h : Continuous (Function.uncurry H₂)) :
    Tendsto (fun n => ∫ x,liftTest (w n) H₂ x ∂clockVol)
      atTop (𝓝 (∫ x,avg (H₂ x)*density m R₀ x ∂clockVol)) := by
  have e := v.density_law.test (fixed (avg_ct h))
  simp only [pair,intervalIntegral.integral_of_le zero_le_one] at e
  have u := (variable_centered v h).add e
  rw [zero_add] at u
  apply u.congr'
  refine Eventually.of_forall fun n => ?_
  have c : Continuous (Function.uncurry fun x z => H₂ x z-avg (H₂ x)) :=
    h.sub ((avg_ct h).comp continuous_fst)
  have i : Integrable (liftTest (w n) (fun x z => H₂ x z - avg (H₂ x))) clockVol :=
    ((lift_ct (w n) c).intervalIntegrable 0 1).1
  have j : Integrable (fun x => avg (H₂ x)*(w n).g x) clockVol :=
    (((avg_ct h).mul (w n).cg).intervalIntegrable 0 1).1
  dsimp only
  rw [←integral_add i j]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [liftTest]; ring)

theorem plug_limit (v : Slices w m R₀) {L : Input → ℝ}
    {ar br cr : ℕ → ℝ → ℝ} (h : Continuous L) (a : Slow ar f) (b : Slow br g)
    (l : Slow cr q) :
    Tendsto (fun n => ∫ x,liftTest (w n) (plug L (ar n) (br n) (cr n)) x ∂clockVol)
      atTop (𝓝 (∫ x,avg (plug L f g q x)*density m R₀ x ∂clockVol)) := by
  have y := plug_ct h a.lim b.lim l.lim
  have r := paired_integral v y
  have c := simultaneous h a b l
  apply Metric.tendsto_nhds.mpr
  intro ε i
  have u := zero_lt_one.trans_le (w 0).large
  let δ := ε / 2 / K
  have d : 0<δ := by unfold δ; positivity
  filter_upwards [Metric.tendsto_nhds.mp r _ (half_pos i),
    Metric.tendstoUniformlyOn_iff.mp c _ d] with n j p
  have e := lift_close (w n) (plug_ct h (a.ct n) (b.ct n) (l.ct n)) y d.le
    (fun x i z h => by rw [←Real.dist_eq,dist_comm];exact (p (x,z) ⟨i,h⟩).le)
  rw [show δ*K=ε/2 from div_mul_cancel₀ _ u.ne'] at e
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt e j).trans_eq (add_halves ε))

end Marks

end Balance
end Material
end Recovery

end

/-! ## Recovering unscaled marks from the frame -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}
namespace Recovery
variable {b c d m M x y s t a h A T ε C : ℝ} {u v f g q l Z X V B R : ℝ → ℝ}
namespace Material
open Evolution Evolution.Sequence
variable {K R₀ : ℝ} {γ : ℝ → ℂ} {z₁ : ForwardImmersion}

namespace Balance
open Label Label.Geometry Dissipation Average Equation
variable {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M} {u₁ : Batch ps c C}
  {P : ℝ} {Y₁ Y₂ Y U : ℝ → ℝ → ℝ} {τ m₁ : ℝ → ℝ} {φ ψ : ℝ → ℝ}
  {J : Projection} {ν : ℝ → Field → ℝ} {B α : ℝ} {Q : Field} {L₁ : Field → ℝ}
open Frenet Dissipation.Gradient Oscillation.Rotor Planar Oscillation.Rotor.Modes
open ForceTest (Mark)
variable {R₀ W₁ W₂ : ℝ → ℝ}
  {δ : ℝ} {e₁ m₂ : ℕ → ℝ} {w v₂ : ∀ n,Axis c K (e₁ n) (m₂ n)}

namespace Marks


variable {H₂ : ℝ → PhasePoint → ℝ} {H₃ : ℕ → ℝ → PhasePoint → ℝ}


theorem directions_slow (p : Paired w v₂ m R₀ W₁ W₂) :
    Slow (fun n => (w n).direction) (fun x => W₁ x/R₀ x^2) ∧
    Slow (fun n => (v₂ n).direction) (fun x => W₂ x/R₀ x^2) := by
  have r := p.sample
  have u (n x) : (w n).root x^2≠0 := pow_ne_zero _ ((w n).root_pos x).ne'
  have v (x) : R₀ x^2≠0 := pow_ne_zero _ (r.positive x).ne'
  refine ⟨p.one.div (r.root.pow 2) u v,?_⟩
  have e : (fun n => (v₂ n).direction) = (fun n x => (v₂ n).raw x/(w n).root x^2) := by
    funext n x
    simp only [Axis.direction,Axis.root,Axis.square,stress2,(p.axes n).same,(p.axes n).moment]
  rw [e]
  exact p.two.div (r.root.pow 2) u v

def n1 (a b : ℝ) (z : PhasePoint) := a*z.2-b*(z.1^2/2)
def n2 (a b : ℝ) (z : PhasePoint) := b*z.2+a*(z.1^2/2)
def tag (r a b : ℝ) (z : PhasePoint) : Mark :=
  (r*z.1,r^2*z.2,⟨n2 a b z,-n1 a b z⟩)

theorem normals {l j : Axis c K ε m} (p : l.Aligned j) (x : ℝ) :
    n1 (l.direction x) (j.direction x) (phaseAt l x)=l.N x ∧
    n2 (l.direction x) (j.direction x) (phaseAt l x)=j.N x := by
  have i := p.project 1 0 x
  have k := p.project 0 1 x
  simp only [one_mul,zero_mul,add_zero,zero_sub,zero_add,sub_zero] at i k
  unfold n1 n2 phaseAt
  simp only [Axis.sine,Axis.cosine] at i k
  exact ⟨by linarith only [i],k.symm⟩

theorem matches_frame {l j : Axis c K ε m} (p : l.Aligned j) (x : ℝ) :
    tag (l.root x) (l.direction x) (j.direction x) (phaseAt l x)=
      (l.u x,l.p x,⟨l.T x,j.T x⟩) := by
  have r := l.root_pos x
  obtain ⟨i,k⟩ := normals p x
  unfold tag
  rw [i,k,p.normal,p.tangent]
  simp only [phaseAt,mul_div_cancel₀ _ r.ne',mul_div_cancel₀ _ (pow_ne_zero 2 r.ne')]

end Marks

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.simultaneous
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.plug_limit
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.directions_slow
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.normals
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Marks.matches_frame
