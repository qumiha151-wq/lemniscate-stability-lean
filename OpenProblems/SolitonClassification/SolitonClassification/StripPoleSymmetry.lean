import SolitonClassification.StripArclengthDomain
import SolitonClassification.ContinuationRealTrace

noncomputable section
open Complex ComplexConjugate Set Filter
open scoped Topology
namespace ClosedSimilarity.CurvatureStrip
open MeromorphicCurvature RationalCurvature CurvatureContinuation

private theorem oddReflect_normal_at {f:ℂ→ℂ} {x z:ℂ} (nf:MeromorphicNFAt f (reflect x z)) :
    MeromorphicNFAt (oddReflect x f) z := by
  have act : AnalyticAt ℂ (reflect x) z := analyticAt_const.sub analyticAt_id
  have nz : deriv (reflect x) z ≠ 0 := by
    have d : HasDerivAt (reflect x) (0-1) z := (hasDerivAt_const z (2*x)).sub (hasDerivAt_id z)
    rw [d.deriv]
    norm_num
  have hn : MeromorphicNFAt (pull x f) z :=
    (meromorphicNFAt_comp_iff_of_deriv_ne_zero act nz).mpr nf
  rcases hn with he|⟨n,g,ga,gn,eq⟩
  · left
    filter_upwards [he] with w hw
    change pull x f w=0 at hw
    change -(pull x f w)=0
    simp [hw]
  · refine Or.inr ⟨n,-g,ga.neg,by simpa using gn,?_⟩
    filter_upwards [eq] with w hw
    change pull x f w=(w-z)^n*g w at hw
    change -(pull x f w)=(w-z)^n*(-g w)
    rw [hw,mul_neg]

theorem strip_odd_reflection {H a b:ℝ} {x:ℂ} {f:ℂ→ℂ} (ap : 0<a)
    (nf : MeromorphicNFOn f (strip H)) (hx : x∈strip H) (sing : ¬AnalyticAt ℂ f x)
    (law : ordinaryResidual a b f =ᶠ[𝓝[≠] x] fun _=>0) :
    ∀z∈strip H,reflect x z∈strip H → f z= -f (reflect x z) := by
  have neg : meromorphicOrderAt f x<0 :=
    lt_of_not_ge (fun h=>sing ((nf hx).meromorphicOrderAt_nonneg_iff_analyticAt.mp h))
  lift meromorphicOrderAt f x to ℤ using LT.lt.ne_top neg with n hn
  obtain ⟨_,c,cs,jet,⟨R,ar,expan⟩,_⟩ := pole_expansion ap (nf hx).meromorphicAt hn.symm
    (WithTop.coe_lt_zero.mp neg) law
  have rg : ordinaryResidual a b (oddReflect x f) =ᶠ[𝓝[≠] x] fun _=>0 := by
    filter_upwards [(reflect_punctured x).eventually law] with z hz
    exact (residual_oddReflect _ _ _ _ _).trans hz
  have localEq : f=ᶠ[𝓝[≠] x] oddReflect x f := by
    apply reflection_of_fifth_uniqueness (regular_difference_of_remainder ar expan)
    intro m d nonneg dn j
    exact pole_difference_order_five jet (jet_odd_simple jet) cs j dn nonneg law rg
  have nx : MeromorphicNFAt (oddReflect x f) x :=
    oddReflect_normal_at (by simpa using nf hx)
  have near := ((nf hx).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds nx).mp localEq
  have eq := normalized_identity_on (strip_reflect_overlap_convex H x).isPreconnected
    (fun z hz=>nf hz.1) (fun z hz=>oddReflect_normal_at (nf hz.2))
    (y:=x) ⟨hx,by simpa using hx⟩ near
  exact fun z hz hr=>eq ⟨hz,hr⟩

theorem strip_conj {H:ℝ} {k:ℝ→ℝ} {f:ℂ→ℂ} (hp:0<H)
    (nf:MeromorphicNFOn f (strip H)) (az:AnalyticAt ℂ f 0)
    (realEq:∀s:ℝ,f (s:ℂ)=(k s:ℂ)) :
    ∀z∈strip H,f (conj z)=conj (f z) := by
  have hj {z:ℂ} (hz:z∈strip H) : conj z∈strip H := by
    simpa [strip] using hz
  have ac : AnalyticAt ℂ (conjugateTrace f) 0 := conjugateTrace_analytic (by simpa using az)
  have germ : conjugateTrace f =ᶠ[𝓝 (0:ℂ)] f := by
    apply (ac.frequently_eq_iff_eventually_eq az).mp
    by_contra! ne
    obtain ⟨t,ht⟩ := ((real_axis_punctured 0).eventually ne).exists
    apply ht
    simp [conjugateTrace,realEq]
  have eq := normalized_identity_on (strip_convex H).isPreconnected
    (fun z hz=>conjugateTrace_normal (nf (hj hz))) (fun z hz=>nf hz)
    (y:=0) (by simpa [strip] using hp) germ
  intro z hz
  simpa [conjugateTrace] using (eq (hj hz)).symm

def poleStep (x:ℂ) := 2*(x-conj x)

theorem poleStep_im (x:ℂ) : (poleStep x).im = 4*x.im := by
  simp [poleStep,mul_im]
  ring

/-- Odd symmetry about the pole and its conjugate entails one compatible
vertical translation throughout the overlap of the two horizontal strips. -/
theorem strip_pole_step {H a b:ℝ} {k:ℝ→ℝ} {x:ℂ} {f:ℂ→ℂ} (ap : 0<a) (hp:0<H)
    (nf : MeromorphicNFOn f (strip H)) (hx : x∈strip H) (sing : ¬AnalyticAt ℂ f x)
    (az:AnalyticAt ℂ f 0) (realEq:∀s:ℝ,f (s:ℂ)=(k s:ℂ))
    (law : ordinaryResidual a b f =ᶠ[𝓝[≠] x] fun _=>0) :
    ∀z∈strip H,z+poleStep x∈strip H → f (z+poleStep x)=f z := by
  have odd:=strip_odd_reflection ap nf hx sing law
  have symm:=strip_conj hp nf az realEq
  have hj {z:ℂ} (hz:z∈strip H) : conj z∈strip H := by simpa [strip] using hz
  have mir (z:ℂ) : conj (reflect (conj x) z)=reflect x (conj z) := by
    simp [reflect,two_mul]
  intro z hz ht
  let w:=reflect (conj x) z
  have hw : w∈strip H := by
    change |(2*conj x-z).im|<H
    change |z.im|<H at hz
    change |(z+poleStep x).im|<H at ht
    rw [add_im,poleStep_im,abs_lt] at ht
    rw [abs_lt] at hz ⊢
    rw [two_mul,sub_im,add_im,conj_im]
    constructor <;> linarith [hz.1,hz.2,ht.1,ht.2]
  have eq : reflect x w=z+poleStep x := by
    dsimp [w,reflect,poleStep]
    ring
  have left:=odd w hw (eq ▸ ht)
  have one:=odd (conj z) (hj hz) ((mir z) ▸ hj hw)
  rw [←mir z,symm z hz,symm w hw] at one
  have two:=congrArg conj one
  simp only [map_neg,conj_conj] at two
  rw [eq] at left
  linear_combination left - two

end ClosedSimilarity.CurvatureStrip
