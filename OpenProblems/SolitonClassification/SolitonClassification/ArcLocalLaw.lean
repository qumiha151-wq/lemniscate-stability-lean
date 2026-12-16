import SolitonClassification.ArcSigned

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace ClosedSimilarity.ShapeMoments.Shooting
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

open Images ClosedUnitFrenetCurve
variable {c : ClosedUnitFrenetCurve} {s t r : ℝ} {m : Marked}

def at_point (c : ClosedUnitFrenetCurve) (a b u w t : ℝ) : Prop :=
  c.positionForce t= -a*c.normalSupport t-b*c.tangentSupport t+u*c.ty t-w*c.tx t

theorem translate_deriv {f g : ℝ → ℝ}
    (e : f =ᶠ[𝓝 t] fun x => g (x+s)) :
    deriv f =ᶠ[𝓝 t] fun x => deriv g (x+s) := by
  filter_upwards [e.deriv] with x h
  rwa [deriv_comp_add_const] at h

theorem translate_law (e : pos c =ᶠ[𝓝 t] pos m.curve ∘ label s 1) :
    at_point c m.dil m.rot m.vx m.vy t := by
  have x : c.x =ᶠ[𝓝 t] fun a => m.curve.x (a+s) := by
    filter_upwards [e] with a h
    simpa only [Function.comp_apply,pos,plane_re,label,one_mul,add_comm s a]
      using congrArg Complex.re h
  have y : c.y =ᶠ[𝓝 t] fun a => m.curve.y (a+s) := by
    filter_upwards [e] with a h
    simpa only [Function.comp_apply,pos,plane_im,label,one_mul,add_comm s a]
      using congrArg Complex.im h
  have u := translate_deriv x
  have v := translate_deriv y
  have k : c.positionCurvature =ᶠ[𝓝 t] (fun a => m.curve.positionCurvature (a+s)) := by
    filter_upwards [u,v,translate_deriv u,translate_deriv v] with a i j l r
    simp only [positionCurvature,i,j,l,r]
  have b : c.tx t=m.curve.tx (t+s) := by
    rw [←(c.dx _).deriv,←(m.curve.dx _).deriv]
    exact u.self_of_nhds
  have d : c.ty t=m.curve.ty (t+s) := by
    rw [←(c.dy _).deriv,←(m.curve.dy _).deriv]
    exact v.self_of_nhds
  unfold at_point positionForce tangentSupport normalSupport
  rw [(translate_deriv (translate_deriv k)).self_of_nhds,k.self_of_nhds,
    x.self_of_nhds,y.self_of_nhds,b,d]
  exact m.fits (t+s)

theorem local_law (h : |r|=1) (e : pos c =ᶠ[𝓝 t] pos m.curve ∘ label s r) :
    at_point c m.dil m.rot m.vx m.vy t := by
  rw [←abs_one] at h
  rcases abs_eq_abs.mp h with rfl|rfl
  · exact translate_law e
  have f : pos c =ᶠ[𝓝 t] pos (signed (false,false) m).curve ∘ label (-s) 1 := by
    filter_upwards [e] with a g
    rw [g]
    simp only [Function.comp_apply,pos,signed,reframe,hand,way,sign, Bool.not_false,
      Bool.false_eq_true,↓reduceIte,label,one_mul,neg_one_mul,
      show -(-s+a)=s+ -a by ring]
  have j := translate_law f
  simpa only [signed,hand,sign,Bool.false_eq_true,↓reduceIte,one_mul] using j

end ClosedSimilarity.ShapeMoments.Shooting
#print axioms ClosedSimilarity.ShapeMoments.Shooting.translate_law
#print axioms ClosedSimilarity.ShapeMoments.Shooting.local_law
