import SolitonClassification.Extensions.BernoulliCodes

/-! # Recovering the codes from physical coordinates

In the circle statement the curvature of the input is arbitrary.
For the figure eight we match the angle in the paper, whose origin
is a point of maximal curvature, with the arclength clock whose
origin is a crossing. -/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology ComplexConjugate
namespace ClosedSimilarity.Extensions

open ClosedSimilarity.ShapeMoments ClosedSimilarity.ShapeMoments.Shooting
open ClosedSimilarity.ShapeMoments.Images
open ClosedSimilarity.Preparation ClosedSimilarity.Families
open Marked
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open BernoulliGeometry

def fourthRootTwo := √(√2)

def orientedRoot (k : ℝ) := if 0<k then fourthRootTwo else -fourthRootTwo

theorem root_data {k : ℝ} (hk : k≠0) :
    0 < orientedRoot k / k ∧ orientedRoot k^4=2 ∧ |orientedRoot k|=fourthRootTwo := by
  have v : 0<fourthRootTwo := by unfold fourthRootTwo; positivity
  have w : fourthRootTwo^4=2 := by
    unfold fourthRootTwo
    rw [show 4=2*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num)]
  rcases lt_or_gt_of_ne hk with t|t
  · rw [orientedRoot,if_neg (not_lt.mpr t.le),abs_neg,abs_of_pos v,
      show (-fourthRootTwo)^4=fourthRootTwo^4 by ring]
    exact ⟨div_pos_of_neg_of_neg (neg_neg_of_pos v) t,w,rfl⟩
  · rw [orientedRoot,if_pos t,abs_of_pos v]
    exact ⟨div_pos v t,w,rfl⟩

theorem circle_curve {c : ClosedUnitFrenetCurve} {k : ℝ} {n : ℕ}
    (hk : k≠0) (j : 0<n) (a : ∀ s,c.k s=k) (b : c.period=2*π*n/|k|) :
    (∀ p, Canonical p ∧ Describes p c ↔ p=circleCode (orientedRoot k) n) ∧
    (∀ q, ImageCode q (Set.range (pos c)) ↔ q=circleKey (-fourthRootTwo)) := by
  obtain ⟨e,r,v⟩ := root_data hk
  have d := circle_legal r j
  let p := circleCode (orientedRoot k) n
  have h : ∀ t,route p t .k=orientedRoot k := by
    have eq : equilibrium p := ⟨rfl,(mul_zero _).symm,r⟩
    obtain ⟨m,w,l⟩ := realizes (p:=p) d.1 d.2.1
    rw [←l] at eq ⊢
    have z : m.curve.k 0=orientedRoot k := congrFun l 2
    rw [from_anchor w]
    exact fun t => (equilibrium_iff w).mp eq t |>.trans z
  have kn : orientedRoot k≠0 := by intro f;rw [f] at e;simp at e
  have g : Describes p c := by
    refine ⟨0,_,e,?_,?_⟩
    · change c.period=orientedRoot k/k*(2*π*n/|orientedRoot k|)
      have w := abs_of_pos e
      rw [abs_div] at w
      rw [b,←w]
      field_simp
    · intro t
      rw [h,a]
      field_simp
  have self := gives_flow d g
  have u := (all_shapes c).mp self
  have f := forget d g
  have l := (contains_traversal f.1 f.2).2
  rw [circleCode,cut_attach] at l
  have im := (code_invariant l).mp (circle_image r j).2
  rw [v] at im
  exact ⟨fun _ => ⟨fun t => u.unique t ⟨d,g⟩,by rintro rfl;exact ⟨d,g⟩⟩,
    fun _ => ⟨fun t => (unlabelled self).unique t im,by rintro rfl;exact im⟩⟩

def clock (θ : ℝ) := arc (θ+π/2)
def ordinate (θ : ℝ) := cos θ/√(1+sin θ^2)
def amplitude (s : ℝ) := height (angle s)
def modelX (θ : ℝ) := cos θ/(1+sin θ^2)
def modelY (θ : ℝ) := modelX θ * sin θ

theorem clock_deriv (θ : ℝ) :
    HasDerivAt clock (√(1+sin θ^2))⁻¹ θ := by
  have g := (arc_deriv (θ+π/2)).comp θ ((hasDerivAt_id' θ).add_const (π/2))
  unfold clock
  simpa only [Function.comp_def,mul_one,BernoulliGeometry.speed,root,cos_add_pi_div_two,neg_sq] using g

theorem physical_position (θ : ℝ) :
    Minimum.lemniscate.x (clock θ)=modelX θ ∧
    Minimum.lemniscate.y (clock θ)=modelY θ ∧
    amplitude (clock θ)=ordinate θ := by
  have e : angle (clock θ)=θ+π/2 := angle_arc _
  have f : amplitude (clock θ)=ordinate θ := by
    rw [amplitude,e,height,root,sin_add_pi_div_two,cos_add_pi_div_two,neg_sq]
    rfl
  refine ⟨?_,?_,f⟩
  · change (beta (angle (clock θ))).re=_
    rw [e,beta,height,BernoulliGeometry.phase]
    simp [Complex.mul_re,root,cos_add_pi_div_two,sin_add_pi_div_two,modelX,
      -Complex.ofReal_sin,-Complex.ofReal_cos]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  · change (beta (angle (clock θ))).im=_
    rw [e,beta,height,BernoulliGeometry.phase]
    simp [Complex.mul_im,root,cos_add_pi_div_two,sin_add_pi_div_two,modelY,modelX,
      -Complex.ofReal_sin,-Complex.ofReal_cos]
    field_simp
    rw [Real.sq_sqrt (by positivity)]

theorem amplitude_ode (s : ℝ) :
    deriv (deriv amplitude) s = -2*amplitude s^3 := by
  have h : deriv amplitude = fun t => BernoulliGeometry.slope (angle t)/3 := by
    funext t
    have e := ((canonical_dk t).div_const 3).deriv
    change deriv (fun x => height (angle x)) t=_
    simpa only [curvature,show ∀ u : ℝ,3*u/3=u from fun _ => by ring] using e
  rw [h,((canonical_dv s).div_const 3).deriv,curvature,amplitude]
  ring

theorem physical_law (θ : ℝ) :
    Minimum.lemniscate.k (clock θ)=3*ordinate θ ∧
    Minimum.lemniscate.normalSupport (clock θ)= -(ordinate θ)^3 ∧
    Minimum.lemniscate.positionForce (clock θ)=15/2*(ordinate θ)^3 := by
  have a := (physical_position θ).2.2
  have b := Minimum.support (clock θ)
  change _= -(amplitude (clock θ))^3 at b
  rw [a] at b
  refine ⟨congrArg (fun u => 3*u) a,b,?_⟩
  have d := Minimum.lemniscate_law (clock θ)
  rw [d,b]
  ring

theorem physical_image :
    ImageCode (eightKey eightScale)
      (Set.range fun θ => Images.plane (modelX θ) (modelY θ)) := by
  have e : ∀ θ, pos Minimum.lemniscate (clock θ)=Images.plane (modelX θ) (modelY θ) := by
    intro θ
    obtain ⟨x,y,_⟩ := physical_position θ
    rw [pos,x,y]
  have h : (Set.range fun θ => Images.plane (modelX θ) (modelY θ)) =
      Set.range (pos Minimum.lemniscate) := by
    ext z
    constructor
    · rintro ⟨θ,rfl⟩
      exact ⟨clock θ,e θ⟩
    · rintro ⟨s,rfl⟩
      refine ⟨angle s-π/2,?_⟩
      dsimp only
      rw [←e,clock,sub_add_cancel,arc_angle]
  rw [h]
  exact (bernoulli_code.2.1 _).mpr rfl

end ClosedSimilarity.Extensions

#print axioms ClosedSimilarity.Extensions.root_data
#print axioms ClosedSimilarity.Extensions.circle_curve
#print axioms ClosedSimilarity.Extensions.clock_deriv
#print axioms ClosedSimilarity.Extensions.physical_position
#print axioms ClosedSimilarity.Extensions.amplitude_ode
#print axioms ClosedSimilarity.Extensions.physical_law
#print axioms ClosedSimilarity.Extensions.physical_image
