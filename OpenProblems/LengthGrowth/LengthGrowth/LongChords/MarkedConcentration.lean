import LengthGrowth.LongChords.ProbeError

/-! # No residual concentration of squared forces on marked sets -/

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

variable {E₄ : ℕ → Set (ℝ × ℝ)}

/-- The two powers used are 0 for marked mass and 2 for dissipation.
The set is read back to material clock and space before integrating. -/
def onEvent (u₁ : Batch ps c C) (E₄ : ℕ → Set (ℝ × ℝ)) (k n : ℕ) (t : ℝ) :=
  let a := movingFrame u₁ first n t
  (∫ x in (fun x => (t,x)) ⁻¹' E₄ n,a.g x*a.f x^k ∂clockVol)*weights ps n t

theorem continuous_square {f : ℝ × ℝ → ℝ} (h : Continuous f) :
    Integrable f (clockVol.prod clockVol) := by
  rw [clockVol,Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

namespace Event

variable (u₁ : Batch ps c C)

theorem integrable (e : ∀ n,MeasurableSet (E₄ n)) (k n : ℕ) :
    Integrable (onEvent u₁ E₄ k n) clockVol := by
  let a := movingFrame u₁ first n
  let F (z : ℝ × ℝ) := (a z.1).g z.2*(a z.1).f z.2^k*weights ps n z.1
  have i : Continuous F := ((moving_g_ct u₁ first n).mul
    ((moving_f_ct u₁ first n).pow k)).mul ((weights_ct ps n).comp continuous_fst)
  refine (((continuous_square i).indicator (e n)).integral_prod_left).congr ?_
  refine Eventually.of_forall fun t => ?_
  let S := (fun x => (t,x)) ⁻¹' E₄ n
  have l : MeasurableSet S := (measurable_const.prodMk measurable_id) (e n)
  have eq : (fun x => (E₄ n).indicator F (t,x))=S.indicator (fun x => F (t,x)) := by
    funext x
    by_cases b : (t,x)∈E₄ n
    · rw [indicator_of_mem b,indicator_of_mem (show x∈S from b)]
    rw [indicator_of_notMem b,indicator_of_notMem (show x∉S from b)]
  dsimp only
  rw [eq,integral_indicator l]
  exact integral_mul_const (μ:=clockVol.restrict S) (weights ps n t) (fun x => (a t).g x*(a t).f x^k)

theorem nonneg (n t) (k : ℕ) : 0≤onEvent u₁ E₄ (2*k) n t := by
  unfold onEvent
  dsimp only
  apply mul_nonneg _ ((ps n).speed_bounds (trim t)).1
  apply integral_nonneg
  intro x
  dsimp only
  rw [pow_mul]
  exact mul_nonneg ((movingFrame u₁ first n t).pg' x).le (pow_nonneg (sq_nonneg _) _)

theorem compare (q : Probe)
    (b : ∀ n t x,x∈Icc (0:ℝ) 1 → |q.read u₁ n t x|≤B) (n t) :
    onEvent u₁ E₄ 2 n t ≤ 2*q.error u₁ n t + 2*B^2*onEvent u₁ E₄ 0 n t := by
  let a := movingFrame u₁ first n t
  let z := q.read u₁ n t
  let S := (fun x => (t,x)) ⁻¹' E₄ n
  have i : Integrable (fun x => a.g x*(a.f x-z x)^2) clockVol :=
    (a.cg.mul ((a.df.continuous.sub (q.read_ct u₁ n t)).pow 2)).intervalIntegrable 0 1 |>.1
  have j : Integrable (fun x => a.g x*a.f x^2) clockVol :=
    (a.cg.mul (a.df.continuous.pow 2)).intervalIntegrable 0 1 |>.1
  have k : Integrable a.g clockVol := (a.cg.intervalIntegrable 0 1).1
  have l := setIntegral_le_integral (s:=S) i
    (Eventually.of_forall fun x => mul_nonneg (a.pg' x).le (sq_nonneg _))
  unfold onEvent Probe.error
  simp only [pow_zero,mul_one,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ ((ps n).speed_bounds (trim t)).1
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ)≤2)) _)
  rw [←integral_const_mul,←integral_const_mul,
    ←integral_add (i.integrableOn.const_mul 2) (k.integrableOn.const_mul (2*B^2))]
  apply integral_mono_ae j.integrableOn
    ((i.integrableOn.const_mul 2).add (k.integrableOn.const_mul (2*B^2)))
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem measurableSet_Ioc)] with x y
  have v : (z x)^2 ≤ B^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (b n t x (Ioc_subset_Icc_self y)) 2
  change a.g x*a.f x^2≤2*(a.g x*(a.f x-z x)^2)+2*B^2*a.g x
  have e : a.f x^2 ≤ 2*(a.f x-z x)^2+2*B^2 := by
    linarith only [v,sq_nonneg (a.f x-2*z x)]
  linarith only [mul_le_mul_of_nonneg_left e (a.pg' x).le]

end Event

end Balance
end Material
end Recovery

end

/-! ## Absence of interior concentration on moving sets -/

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

variable {E₄ : ℕ → Set (ℝ × ℝ)}

namespace Event

theorem vanishing (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (e : ∀ n,MeasurableSet (E₄ n))
    (a : Tendsto (fun n => ∫ t,onEvent u₁ E₄ 0 n t ∂clockVol) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in inside T τ,onEvent u₁ E₄ 2 n t ∂clockVol) atTop (𝓝 0) := by
  have p (n) : 0≤onEvent u₁ E₄ 2 n := fun t => nonneg u₁ n t 1
  have l (n) : 0≤onEvent u₁ E₄ 0 n := fun t => nonneg u₁ n t 0
  apply tendsto_order.mpr
  refine ⟨fun _ k => Eventually.of_forall fun n => k.trans_le (integral_nonneg (p n)),?_⟩
  intro ε h
  apply Probe.tight (b₁:=onEvent u₁ E₄ 2) v₁ d (D:=2) (by norm_num) _ h
  intro q δ y
  obtain ⟨A,c⟩ := q.estimate v₁ (D:=2) (by norm_num) y
  obtain ⟨B,_,w⟩ := q.cap u₁
  have u := a.const_mul (2*B^2)
  rw [mul_zero] at u
  refine ⟨A,?_⟩
  intro K i k
  have m := c K i k
  refine ⟨integrable u₁ e 2,m.dst,?_⟩
  intro S s r j
  filter_upwards [m.bound _ s _ (half_pos j),u.eventually (gt_mem_nhds (half_pos j))] with n b z
  have g := integrable u₁ e 0 n
  have f := g.const_mul (2*B^2)
  have v := integral_mono ((integrable u₁ e 2 n).integrableOn (s:=S))
    ((m.src n).add f).integrableOn (fun t => compare u₁ q w n t)
  erw [integral_add (m.src n).integrableOn f.integrableOn,integral_const_mul
    (2*B^2)] at v
  have o := mul_le_mul_of_nonneg_left
    (setIntegral_le_integral (s:=S) g (Eventually.of_forall (l n)))
    (by positivity : 0≤2*B^2)
  linarith only [v,o,b,z]

theorem localized (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (e : ∀ n,MeasurableSet (E₄ n))
    (a : Tendsto (fun n => ∫ t,onEvent u₁ E₄ 0 n t ∂clockVol) atTop (𝓝 0))
    (h : Continuous χ) (i : ∀ t∈Icc (0:ℝ) 1,0≤χ t)
    (s : ∀ t∈Icc (0:ℝ) 1,χ t≠0 → t∈inside T τ) :
    Tendsto (fun n => ∫ t,χ t*onEvent u₁ E₄ 2 n t ∂clockVol) atTop (𝓝 0) := by
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn h.continuousOn
  have u := (vanishing v₁ d e a).const_mul B
  rw [mul_zero] at u
  refine squeeze_zero ?_ ?_ u
  · intro n
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t y
    exact mul_nonneg (i _ (Ioc_subset_Icc_self y)) (nonneg u₁ n t 1)
  intro n
  have w := integrable u₁ e 2 n
  have r := inside_set v₁.clock
  have z : ∀ᵐ t ∂clockVol,‖χ t‖≤B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t y
    exact b t (Ioc_subset_Icc_self y)
  apply le_trans (b:=∫ t,(inside T τ).indicator (fun t => B*onEvent u₁ E₄ 2 n t) t ∂clockVol)
  · apply integral_mono_ae (w.bdd_mul h.aestronglyMeasurable z) ((w.const_mul B).indicator r)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,z] with t y k
    by_cases l : t∈inside T τ
    · rw [indicator_of_mem l]
      exact mul_le_mul_of_nonneg_right ((le_norm_self _).trans k) (nonneg u₁ n t 1)
    have v : χ t=0 := by_contra fun v => l (s t (Ioc_subset_Icc_self y) v)
    simp only [v,zero_mul,indicator_of_notMem l,le_refl]
  rw [integral_indicator r,integral_const_mul]

end Event

end Balance
end Material
end Recovery

end

/-! ## Force squared on moving Borel sets in the marked space -/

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

variable {E₄ : ℕ → Set (ℝ × ℝ)}

open ForceTest (Mark)

/-- Coordinate order: clock, material label, and the three marks. -/
def tagged (u₁ : Batch ps c C) (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ × Mark :=
  (z.1,z.2,stamped u₁ n (trim z.1) z.2)

theorem tagged_ct (u₁ : Batch ps c C) (n) : Continuous (tagged u₁ n) := by
  have v : Continuous (fun t => (ps n).phys (trim t)) :=
    (ps n).lipschitz.1.continuousOn.comp_continuous trim_ct trim_mem
  have w : Continuous (fun z : ℝ × ℝ => (ps n).phys (trim z.1)) := v.comp continuous_fst
  have e := (path (u₁.smooth n)).ci.comp (w.prodMk continuous_snd)
  have a := (ForceTest.mark_ct (u₁.smooth n)).comp (w.prodMk e)
  have b := continuous_fst.prodMk (continuous_snd.prodMk a)
  exact b

/-- Integration against the marked measure, with force raised to power 0 or 2. -/
def markedIntegral (u₁ : Batch ps c C) (E : ℕ → Set (ℝ × ℝ × Mark))
    (χ : ℝ → ℝ) (k n : ℕ) :=
  ∫ t,χ t*onEvent u₁ (fun i => tagged u₁ i ⁻¹' E i) k n t ∂clockVol

theorem no_concentration (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    {E : ℕ → Set (ℝ × ℝ × Mark)} (e : ∀ n,MeasurableSet (E n))
    (a : Tendsto (markedIntegral u₁ E (fun _ => 1) 0) atTop (𝓝 0))
    (h : Continuous χ) (i : ∀ t∈Icc (0:ℝ) 1,0≤χ t)
    (s : ∀ t∈Icc (0:ℝ) 1,χ t≠0 → t∈inside T τ) :
    Tendsto (markedIntegral u₁ E χ 2) atTop (𝓝 0) := by
  change Tendsto (fun n => ∫ t,1*onEvent u₁ (fun j => tagged u₁ j ⁻¹' E j) 0 n t ∂clockVol)
    atTop (𝓝 0) at a
  simp only [one_mul] at a
  exact Event.localized v₁ d (fun n => (tagged_ct u₁ n).measurable (e n)) a h i s

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Event.integrable
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Event.nonneg
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Event.compare
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Event.vanishing
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Event.localized
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.tagged_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.no_concentration
