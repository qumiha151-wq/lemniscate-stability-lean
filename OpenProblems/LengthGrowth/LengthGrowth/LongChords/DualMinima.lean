import LengthGrowth.LongChords.OptimalVelocity

/-! # Localization and countable approximation of the projection cost -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

variable {μ : Measure ℝ} {b₁ : ℕ → ℝ → ℝ}

/-- An integral comparison that is local in the clock variable. -/
structure Ceiling (μ : Measure ℝ) (b₁ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  src : ∀ n, Integrable (b₁ n) μ
  dst : Integrable f μ
  bound : ∀ S : Set ℝ, MeasurableSet S → ∀ ε : ℝ, 0<ε →
    ∀ᶠ n in atTop,(∫ t in S,b₁ n t ∂μ) ≤ (∫ t in S,f t ∂μ) + ε

namespace Ceiling

theorem meet (a : Ceiling μ b₁ f) (b : Ceiling μ b₁ g) : Ceiling μ b₁ (f ⊓ g) := by
  have i := a.dst.inf b.dst
  refine ⟨a.src,i,?_⟩
  intro S s ε e
  let A := a.dst.aemeasurable
  let B := b.dst.aemeasurable
  let U := {t | A.mk f t ≤ B.mk g t}
  have u : MeasurableSet U := measurableSet_le A.measurable_mk B.measurable_mk
  have split {r : ℝ → ℝ} (p : Integrable r μ) :
      (∫ t in U ∩ S,r t ∂μ)+(∫ t in Uᶜ ∩ S,r t ∂μ) = ∫ t in S,r t ∂μ := by
    rw [←Measure.restrict_restrict u,←Measure.restrict_restrict u.compl]
    exact integral_add_compl u p.integrableOn
  have l : (∫ t in U ∩ S,(f ⊓ g) t ∂μ)=∫ t in U ∩ S,f t ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (u.inter s),ae_restrict_of_ae A.ae_eq_mk,
      ae_restrict_of_ae B.ae_eq_mk] with t j y z
    exact min_eq_left (y.trans_le (j.1.trans_eq z.symm))
  have r : (∫ t in Uᶜ ∩ S,(f ⊓ g) t ∂μ)=∫ t in Uᶜ ∩ S,g t ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (u.compl.inter s),ae_restrict_of_ae A.ae_eq_mk,
      ae_restrict_of_ae B.ae_eq_mk] with t j y z
    exact min_eq_right (z.trans_le ((le_of_not_ge (show ¬A.mk f t ≤ B.mk g t from j.1)).trans_eq y.symm))
  filter_upwards [a.bound _ (u.inter s) _ (half_pos e),b.bound _ (u.compl.inter s) _
    (half_pos e)] with n j k
  rw [←split (a.src n),←split i,l,r]
  linarith only [j,k]

def best (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F 0
  | n+1 => best F n ⊓ F (n+1)

variable {H₃ : ℕ → ℝ → ℝ}

theorem best_le {n k : ℕ} (h : k ≤ n) : best H₃ n ≤ H₃ k := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact le_rfl
  | succ n ih =>
    rw [best]
    rcases h.eq_or_lt with rfl|l
    · exact inf_le_right
    exact inf_le_left.trans (ih (Nat.le_of_lt_succ l))

theorem small (a : ∀ k,Ceiling μ b₁ (H₃ k)) (m : MeasurableSet G₀)
    (h : ∀ᵐ t ∂μ,t∈G₀ → (∀ k,0≤H₃ k t) ∧ (∀ ε : ℝ,0<ε → ∃ k,H₃ k t<ε))
    (p : 0<ε) : ∀ᶠ n in atTop,(∫ t in G₀,b₁ n t ∂μ)<ε := by
  have r (n) : Ceiling μ b₁ (best H₃ n) := by
    induction n with
    | zero => exact a 0
    | succ n ih => exact ih.meet (a _)
  have w := (ae_restrict_iff' m).mpr h
  have u (t) (k : ∀ i,0≤H₃ i t) (n) : 0≤best H₃ n t := by
    induction n with
    | zero => exact k 0
    | succ n ih => exact le_min ih (k _)
  have d : Tendsto (fun n => ∫ t in G₀,best H₃ n t ∂μ) atTop (𝓝 0) := by
    rw [←show (∫ _t in G₀,(0:ℝ) ∂μ)=0 from integral_zero ..]
    apply tendsto_integral_of_dominated_convergence (H₃ 0)
      (fun n => (r n).dst.integrableOn.aestronglyMeasurable) (a 0).dst.integrableOn
    · intro n
      filter_upwards [w] with t k
      rw [Real.norm_eq_abs,abs_of_nonneg (u t k.1 n)]
      exact best_le (Nat.zero_le n) t
    filter_upwards [w] with t k
    apply tendsto_order.mpr
    refine ⟨fun _ l => Eventually.of_forall fun n => l.trans_le (u t k.1 n),?_⟩
    intro b y
    obtain ⟨i,j⟩ := k.2 _ y
    exact (eventually_ge_atTop i).mono fun n l => lt_of_le_of_lt (best_le l t) j
  obtain ⟨k,j⟩ := (d.eventually (gt_mem_nhds (half_pos p))).exists
  filter_upwards [(r k).bound _ m _ (half_pos p)] with n l
  linarith only [j,l]

end Ceiling

end Balance
end Material
end Recovery

end

/-! ## A single sequence of smooth probes recovers the full projection cost -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

variable {μ : Measure ℝ} {b₁ : ℕ → ℝ → ℝ}

/-- The countable family uses only spatial tests, independent of the limiting time. -/
structure Probe where
  left : ℝ → ℝ
  right : ℝ → ℝ
  hl : ContDiff ℝ 1 left
  hr : ContDiff ℝ 1 right

namespace Probe

def code (q : Probe) := encode (fun _ => 1) q.left q.right
abbrev Pool := Set.range code

instance : Nonempty Pool := ⟨⟨_,⟨fun _ => 0,fun _ => 0,contDiff_const,contDiff_const⟩,rfl⟩⟩
def pick (n : ℕ) : Probe := (TopologicalSpace.denseSeq Pool n).property.choose
theorem pick_eq (n : ℕ) : (pick n).code = (TopologicalSpace.denseSeq Pool n).val :=
  (TopologicalSpace.denseSeq Pool n).property.choose_spec

def score (q : Probe) (m : ℝ) (R₀ W₁ W₂ : ℝ → ℝ) :=
  dualValue m R₀ W₁ W₂ q.left q.right (fun _ => 1)

theorem extend (a : Data m R₀ W₁ W₂)
    (k : ∀ n,α*(pick n).score m R₀ W₁ W₂ ≤ B) (q : Probe) :
    α*q.score m R₀ W₁ W₂ ≤ B := by
  have h (e : Pool) : α*value m R₀ W₁ W₂ e.val ≤ B := by
    apply (TopologicalSpace.denseRange_denseSeq Pool).induction_on
      (p:=fun e => α*value m R₀ W₁ W₂ e.val ≤ B) e
      (isClosed_le (continuous_const.mul ((value_ct a).comp continuous_subtype_val))
        continuous_const)
    intro n
    rw [←pick_eq,code,value_eq (pick n).hl (pick n).hr contDiff_const]
    exact k n
  have j := h ⟨q.code,q,rfl⟩
  change α*value m R₀ W₁ W₂ (encode (fun _ => 1) q.left q.right)≤B at j
  rw [value_eq q.hl q.hr contDiff_const] at j
  exact j

theorem complete (z : Sharp m α R₀ W₁ W₂ L₁)
    (k : ∀ n,α*(pick n).score m R₀ W₁ W₂ ≤ B) :
    α*pair (fun _ => 1) (squareCost m R₀ W₁ W₂) ≤ B := by
  obtain ⟨u,w,_⟩ := admissible z.data z.first z.second
  obtain ⟨A,i,e⟩ := approx_sq u
  obtain ⟨G,l,d⟩ := approx_sq w
  have c : Continuous (fun x => 1*(2*density m R₀ x/3)) :=
    continuous_const.mul ((continuous_const.mul (density_ct z.data)).div_const _)
  obtain ⟨K,h₀⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
  have t := (tendsto_const_nhds (x:=α*pair (fun _ => 1) (squareCost m R₀ W₁ W₂))).sub
    (((e.add d).const_mul K).const_mul α)
  rw [add_zero,mul_zero,mul_zero,sub_zero] at t
  apply le_of_tendsto' t
  intro n
  have j := integrated_bound (q:=fun _ => 1) (B:=K) z.data z.root_eq z.first z.second
    (i n) (l n) contDiff_const (fun _ _ => zero_le_one)
    (fun x g => le_trans (le_abs_self _) ((Real.norm_eq_abs _).symm.trans_le (h₀ x g)))
  have u₀ := extend z.data k ⟨A n,G n,i n,l n⟩
  simp only [score] at u₀
  linarith only [mul_le_mul_of_nonneg_left j z.speed.le,u₀]

end Probe

theorem inside_set (cl : Clocks ps τ m₁) : MeasurableSet (inside T τ) := by
  have c : Continuous (τ ∘ trim) := by
    have a := cl.scale.ac.continuousOn
    rw [uIcc_of_le zero_le_one] at a
    exact a.comp_continuous trim_ct trim_mem
  have e : inside T τ = Icc (0:ℝ) 1 ∩ (τ ∘ trim) ⁻¹' Ioo 0 T := by
    ext t
    change (t∈Icc (0:ℝ) 1 ∧ τ t∈Ioo 0 T) ↔ (t∈Icc (0:ℝ) 1 ∧ τ (trim t)∈Ioo 0 T)
    exact and_congr_right fun h => by rw [trim_eq h]
  rw [e]
  exact measurableSet_Icc.inter (c.measurable measurableSet_Ioo)

end Balance
end Material
end Recovery

end

/-! ## Countable localization of clipped duality gaps -/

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

variable {U₁ U₂ : ℝ → ℝ → ℝ} {κ : ℝ} {χ : ℝ → ℝ}
  {A₁ A₂ : ℝ → ℝ → ℝ → ℝ} {D₁ : ℝ → ℝ}

variable {F G : ℝ → ℝ → ℝ}

open Frenet Dissipation.Gradient Oscillation.Rotor Planar
variable {R₀ W₁ W₂ Z₁ Z₂ : ℝ → ℝ}

variable {δ U₀ : ℝ}

variable {I₀ : Set ℝ}

variable {r₀ a₀ b₀ L₀ : ℝ} {N₁ J₁ : ℝ → ℝ → ℝ}

variable {r₁ : ℝ → ℝ}

variable {E₁ : ℕ → ℝ → ℝ}

variable {W : ℝ → (ℝ → ℝ) → ℝ}

variable {A₀ n₀ H₀ : ℝ → ℝ} {A₃ : ℝ → ℝ → ℝ}

variable {A₄ n₄ X₄ : ℝ → ℝ} {d₁ d₂ : ℝ}

variable {v₀ : ℕ → ℝ}

variable {d₃ : ℝ} {W₀ : ℝ → (ℝ → ℝ) → ℝ}

variable {R₃ Z₃ A₅ : ℝ → ℝ}

variable {H₁ H₂ : ℝ}

variable {z₀ : Phase.Slice P}

variable {H : ℝ}

variable {ρ : ℝ → ℝ}

variable {Z₄ : ℝ → Phase.Slice P} {E₀ N₀ : ℝ → ℝ} {G₀ : Set ℝ}

open Phase.Time (actualMass actualLength Energy)
open Phase.Transport (Link Change)

variable {μ : Measure ℝ} {b₁ : ℕ → ℝ → ℝ}

namespace Probe

def atLimit (q : Probe) (m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  workLimit m₁ Y₁ Y₂ q.left q.right (fun _ => 1) t

def margin (q : Probe) (T D K δ : ℝ) (τ m₁ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) (t) :=
  D*(rateLoss T m₁ τ t - truncate K (q.atLimit m₁ Y₁ Y₂ t)*deriv τ t + δ)

theorem strict (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (p : 0<D) :
    ∀ᵐ t ∂clockVol, t∈inside T τ →
      (∀ q : Probe,∀ K δ : ℝ,0≤K → 0≤δ → 0≤q.margin T D K δ τ m₁ Y₁ Y₂ t) ∧
      (∀ ε : ℝ,0<ε → ∃ i,D*(rateLoss T m₁ τ t-
        deriv τ t*(pick i).atLimit m₁ Y₁ Y₂ t)<ε) := by
  have one : field (fun _ => 1)=1 := by
    ext x
    exact field_eq continuousOn_const _
  filter_upwards [interior_exact v₁ d,d.mass,d.simultaneous v₁] with t l h r x
  obtain ⟨a,e,u⟩ := l x
  have y := e (fun _ => 1) continuous_const
  rw [one,h] at y
  constructor
  · intro q K δ i j
    have k := r q.left q.right (fun _ => 1) q.hl q.hr contDiff_const (fun _ _ => zero_le_one)
    rw [one,h] at k
    have f : 0≤rateLoss T m₁ τ t := h ▸ (d.positive t).pos 1 zero_le_one
    apply mul_nonneg p.le
    refine add_nonneg (sub_nonneg.mpr ?_) j
    rw [mul_comm]
    simp only [truncate,mul_max_of_nonneg _ _ a.le]
    exact max_le ((mul_nonpos_of_nonneg_of_nonpos a.le (neg_nonpos.mpr i)).trans f)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) a.le).trans k)
  intro ε b
  by_contra! no
  have g : rateLoss T m₁ τ t ≤ rateLoss T m₁ τ t - ε/D := by
    apply y.trans_le
    apply complete u.flow.local_loss
    intro i
    have z := (div_le_iff₀' p).mpr (no i)
    exact le_sub_comm.mp z
  linarith only [g,div_pos b p]

theorem tight (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν) (p : 0<D)
    (h : ∀ q : Probe,∀ δ : ℝ,0<δ → ∃ B : ℝ,∀ K : ℝ,B≤K → 0≤K →
      Ceiling clockVol b₁ (q.margin T D K δ τ m₁ Y₁ Y₂))
    (w : 0<ε) : ∀ᶠ n in atTop,(∫ t in inside T τ,b₁ n t ∂clockVol)<ε := by
  let δ (j : ℕ) : ℝ := 1/(j+1:ℝ)
  have y (j) : 0<δ j := by unfold δ; positivity
  choose R r using fun i j => h (pick i) _ (y j)
  let K (i j : ℕ) := max (R i j) (j:ℝ)
  have c (i j) : 0≤K i j := le_max_of_le_right (Nat.cast_nonneg j)
  let H (n : ℕ) :=
    let i := n.unpair.1
    let j := n.unpair.2
    (pick i).margin T D (K i j) (δ j) τ m₁ Y₁ Y₂
  refine Ceiling.small (H₃:=H)
    (fun n => r n.unpair.1 n.unpair.2 _ (le_max_left _ _) (c _ _)) (inside_set v₁.clock) ?_ w
  filter_upwards [strict v₁ d p] with t f x
  obtain ⟨l,m⟩ := f x
  refine ⟨fun n => l _ _ _ (c _ _) (y _).le,?_⟩
  intro ε b
  obtain ⟨i,o⟩ := m _ (half_pos b)
  let W := (pick i).atLimit m₁ Y₁ Y₂ t
  have e : Tendsto (fun j => D*δ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul D
  obtain ⟨j,g,u⟩ := ((e.eventually (gt_mem_nhds (half_pos b))).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop |W|))).exists
  have a : |W|≤K i j := le_max_of_le_right u
  have z : truncate (K i j) W=W :=
    (congrArg (max (-(K i j))) (min_eq_right (abs_le.mp a).2)).trans
      (max_eq_right (abs_le.mp a).1)
  refine ⟨Nat.pair i j,?_⟩
  simp only [H,Nat.unpair_pair,margin,z,←show W=(pick i).atLimit m₁ Y₁ Y₂ t from rfl]
  change D*(rateLoss T m₁ τ t - deriv τ t*W)<ε/2 at o
  linarith only [g,o]

end Probe

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Ceiling.meet
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Ceiling.small
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.complete
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.inside_set
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.strict
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Probe.tight
