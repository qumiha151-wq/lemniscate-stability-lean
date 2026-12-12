import LengthGrowth.ActualFlow.JoinWeak
import LengthGrowth.ActualFlow.JoinFields

/-! Read the Hilbert-space weak equation as an iterated integral.
The derivative of the weighted unknown includes the shift η. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

open scoped ComplexConjugate ContDiff

def density (η : ℝ) (f g u v : ℂ) : ℂ :=
  conj g * u + conj f * (v + (η:ℂ) * u)

def pairFn (η : ℝ) (f g : ℝ → ℝ → ℂ) (u v : ℝ → H) (t x : ℝ) : ℂ :=
  density η (f t x) (g t x) (u t x) (v t x)

theorem spatial_pair (η L : ℝ) {f g : ℝ → ℂ} {F G : H}
    (hf : ⇑F =ᵐ[half] f) (hg : ⇑G =ᵐ[half] g)
    (hz : ∀ x, L ≤ x → f x = 0 ∧ g x = 0) (u v : H) :
    IntegrableOn (fun x => density η (f x) (g x) (u x) (v x)) (Ioc 0 L) ∧
    (∫ x in Ioc 0 L, density η (f x) (g x) (u x) (v x)) =
      inner ℂ G u + inner ℂ F (v + η • u) := by
  let d (x : ℝ) := density η (f x) (g x) (u x) (v x)
  have he : (fun x => inner ℂ (G x) (u x) + inner ℂ (F x) ((v + η • u) x)) =ᵐ[half] d := by
    filter_upwards [hf,hg,Lp.coeFn_add v (η • u),Lp.coeFn_smul η u] with x ht hs ha hb
    simp only [ht,hs,ha,hb,Pi.add_apply,Pi.smul_apply,RCLike.inner_apply',Complex.real_smul,
      d,density]
  have h₁ := L2.integrable_inner (𝕜 := ℂ) G u
  have h₂ := L2.integrable_inner (𝕜 := ℂ) F (v + η • u)
  have sub : Ioc (0:ℝ) L ⊆ Ioi 0 := fun _ hx => hx.1
  constructor
  · exact ((h₁.add h₂).congr he).mono_measure (Measure.restrict_mono_set _ sub)
  · rw [L2.inner_def,L2.inner_def,← integral_add h₁ h₂,integral_congr_ae he]
    change (∫ x in Ioc 0 L, d x) = ∫ x in Ioi 0, d x
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi sub
    intro x hx
    have hx' : L ≤ x := le_of_not_gt (fun h => hx.2 ⟨hx.1,h.le⟩)
    obtain ⟨h,k⟩ := hz x hx'
    simp [d,density,h,k]

theorem chart_integral {V : Submodule ℂ Jet} {A : V →L[ℂ] H} {η : ℝ}
    {p : Time V} {q : Time H} {data : Forcing} (h : Response A η data p q)
    {F : ℝ → H} (hc : ContDiff ℝ 1 F) (hs : HasCompactSupport F)
    {f g : ℝ → ℝ → ℂ} (hr : ∀ t, (⇑(F t) =ᵐ[half] f t) ∧ (⇑(deriv F t) =ᵐ[half] g t))
    (L : ℝ → ℝ) (hz : ∀ t x, L t ≤ x → f t x = 0 ∧ g t x = 0)
    (ht : ∀ t x, t ≤ 0 → f t x = 0 ∧ g t x = 0) :
    let d := pairFn η f g (fun t => (p t).val 0) q
    (∀ t, IntegrableOn (d t) (Ioc 0 (L t))) ∧
    Integrable (fun t => ∫ x in Ioc 0 (L t), d t x) half ∧
    (∫ t, (∫ x in Ioc 0 (L t), d t x) ∂half) = 0 := by
  let u (t : ℝ) := (p t).val 0
  let v := rateFn η p q
  let d := pairFn η f g u q
  let b (t : ℝ) := ∫ x in Ioc 0 (L t), d t x
  have he (t : ℝ) := spatial_pair η (L t) (hr t).1 (hr t).2 (hz t) (u t) (q t)
  have eq : b = fun t => inner ℂ (deriv F t) (u t) + inner ℂ (F t) (v t) :=
    funext fun t => (he t).2
  have hu : MemLp u 2 volume := (readJet V 0).comp_memLp' (Lp.memLp p)
  have hv := rate_mem η p q
  have hu' := integrable_inner_test hu (hc.continuous_deriv le_rfl) hs.deriv
  have hv' := integrable_inner_test hv hc.continuous hs
  have hb : Integrable b volume := by rw [eq]; exact hu'.add hv'
  refine ⟨fun t => (he t).1,hb.restrict,?_⟩
  change (∫ t in Ioi 0, b t) = 0
  have ez : ∀ t ∉ Ioi (0:ℝ), b t = 0 := by
    intro t ht'
    have h₀ (x) := ht t x (le_of_not_gt ht')
    simp [b,d,pairFn,density,fun x => (h₀ x).1,fun x => (h₀ x).2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ez,eq,integral_add hu' hv',
    weak_inner hu hv h.weak hc hs]
  exact neg_add_cancel _

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.chart_integral
