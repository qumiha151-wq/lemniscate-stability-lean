import SolitonClassification.StressGermContinuation
import SolitonClassification.AnalyticSolitonTest

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ClosedSimilarity.IntrinsicRecognition
open ScalarReconstruction

/-- The Wronskian and one positive regular anchor characterize even smooth
periodic curvature. The rank at other points follows by continuation. -/
theorem smooth_anchor_iff {k : ℝ→ℝ} {L : ℝ} (hk : ContDiff ℝ ∞ k)
    (period : Function.Periodic k L) (non : ∃x y,k x≠k y) :
    anchorTest k ↔ ∃a>0,∃b : ℝ,∃u : PeriodicSupportProfile a b L,u.k=k := by
  constructor
  · rintro ⟨W,⟨s,nz,pos⟩⟩
    let f:=firstColumn k
    let g:=deriv k
    let h:=curvatureLoad k
    let A:=fitA f g h s
    let B:=fitB f g h s
    have df : ContDiff ℝ ∞ f:=hk.pow 2
    have dg : ContDiff ℝ ∞ g:=(contDiff_infty_iff_deriv.mp hk).2
    have dh:=load_smooth hk
    have derivC {p : ℝ→ℝ} (d : ContDiff ℝ ∞ p) := (contDiff_infty_iff_deriv.mp d).2
    have cm : Continuous (minor f g) :=
      (df.continuous.mul (derivC dg).continuous).sub ((derivC df).continuous.mul dg.continuous)
    obtain ⟨x,y,hs,inc⟩:=(cm.continuousAt.eventually_ne nz).exists_Ioo_subset
    have onI {p : ℝ→ℝ} (d : ContDiff ℝ ∞ p) : DifferentiableOn ℝ p (Ioo x y) :=
      (d.differentiable (by simp)).differentiableOn
    have law : h=ᶠ[𝓝 s] fun t=>A*f t+B*g t := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact regular_interval hs (onI df) (onI dg) (onI dh) (onI (derivC df)) (onI (derivC dg))
        (onI (derivC dh)) (fun t ht=>inc ht) (fun t _=>W t) t ht
    have kn : k s≠0 := by
      intro zero
      have sq : deriv (firstColumn k) s=(2:ℝ)*k s^(2-1)*deriv k s :=
        ((hk.differentiable (by simp) s).hasDerivAt.pow 2).deriv
      apply nz
      simp [minor,sq,firstColumn,zero]
    obtain ⟨u,matchS⟩:=anchor_reference hk (a:=A) (b:=B) pos kn law
    have nu : ∃x y,u.k x≠u.k y := by
      by_contra! const
      have germ : k=ᶠ[𝓝 s] (fun _=>u.k s) := matchS.trans (Eventually.of_forall (fun t=>const t s))
      have z1:=germ.deriv.self_of_nhds
      have z2:=germ.deriv.deriv.self_of_nhds
      have dz : deriv (fun _ : ℝ=>u.k s)=(fun _=>0) := funext fun _=>deriv_const ..
      rw [dz,deriv_const] at z2
      rw [deriv_const] at z1
      exact nz (by unfold minor; rw [z1,z2]; ring)
    have cl:=agreement_closed hk u pos nu W
    have op : IsOpen (agreement k u.k) := by
      apply isOpen_iff_mem_nhds.mpr
      intro t ht
      exact (show k=ᶠ[𝓝 t] u.k from ht).eventually_nhds
    have univE:=(show IsClopen (agreement k u.k) from ⟨cl,op⟩).eq_univ ⟨s,matchS⟩
    have equal : k=u.k := by
      funext t
      have eg : t∈agreement k u.k := univE.symm ▸ mem_univ t
      exact (show k=ᶠ[𝓝 t] u.k from eg).self_of_nhds
    have scalar : ScalarEquation k A B := equal.symm ▸ scalarEquation_of_periodicSupportProfile u
    have ap : 0<A:=pos
    exact ⟨A,ap,B,(scalarEquation_iff_exists_periodicSupportProfile hk period ⟨s,kn⟩ (by positivity)).mp scalar⟩
  · intro data
    have h:=(sixth_test_iff hk period non).mpr data
    exact ⟨h.1,h.2.2⟩

theorem closed_immersion_of_anchor {k : ℝ→ℝ} {L : ℝ} (hk : ContDiff ℝ ∞ k)
    (period : Function.Periodic k L) (non : ∃s t,k s≠k t) (hL : 0<L)
    (m : ℤ) (turn : (∫ s in 0..L,k s)=m*(2*Real.pi)) (test : anchorTest k) :
    ∃ a>0,∃ b : ℝ,∃ X Y : ℝ→ℝ, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧
      Function.Periodic X L ∧ Function.Periodic Y L ∧
      (∀s,deriv X s^2+deriv Y s^2=1) ∧
      (∀s,deriv X s*deriv (deriv Y) s-deriv Y s*deriv (deriv X) s=k s) ∧
      (∀s,deriv (deriv k) s+k s^3/2= -a*(X s*(-deriv Y s)+Y s*deriv X s)-
          b*(X s*deriv X s+Y s*deriv Y s)) :=
  closed_immersion_of_sixth_test hk period non hL m turn
    ((sixth_test_iff hk period non).mpr ((smooth_anchor_iff hk period non).mp test))

#print axioms smooth_anchor_iff
#print axioms closed_immersion_of_anchor
end ClosedSimilarity.IntrinsicRecognition
