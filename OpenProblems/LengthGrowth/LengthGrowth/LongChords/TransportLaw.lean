import LengthGrowth.LongChords.ReturningSlopes

/-! # Weak time derivative in the transported phase variable -/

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

structure Passage (T P D C K d₁ d₂ : ℝ) (τ : ℝ → ℝ) (Y A₃ N₁ : ℝ → ℝ → ℝ)
    (W W₀ : ℝ → (ℝ → ℝ) → ℝ) : Prop where
  curve : Channel T d₁ τ Y W
  phase : Channel T d₂ τ A₃ W₀
  joint : Continuous (Function.uncurry Y)
  uniform : ∀ t,LipschitzWith C.toNNReal (Y t)
  gauge : ∀ t∈inside T τ,Gauge P D (A₃ t) (N₁ t)
  follows : ∀ t∈inside T τ,Follows C K (A₃ t) (N₁ t) (Y t)

def reading (P : ℝ) (φ : ℝ → ℝ) (A₃ Y : ℝ → ℝ → ℝ) (t) :=
  Phase.pair P φ (newCurve A₃ Y t)

theorem Passage.lip (z : Passage T P D C K d₁ d₂ τ Y A₃ N₁ W W₀)
    (p : 0<P) (i : Continuous φ) (l : Function.Periodic φ P) :
    ∃ H,LipschitzOnWith H (reading P φ A₃ Y) (inside T τ) := by
  obtain ⟨L,h⟩ := primitive_lip p i l
  obtain ⟨M,u⟩ := circle_bounded p i l
  refine ⟨(M*D*d₁+(C.toNNReal:ℝ)*L*d₂).toNNReal,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro t y s r
  have a := z.gauge s r
  have b := z.gauge t y
  have k : Phase.Sq 1 (loadTest φ (A₃ s) (N₁ s)) := sq_ct (i.comp a.cont) a.square
  have j : rms 1 (loadTest φ (A₃ s) (N₁ s))≤M*D := by
    apply (rms_mul zero_lt_one (i.comp a.cont) a.square (D:=(M:ℝ))
      (fun x _ => by simpa only [←Real.norm_eq_abs,coe_nnnorm,Function.comp_apply] using NNReal.coe_le_coe.mpr (u (A₃ s x)))).trans
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    simpa using rms_le_bound zero_lt_one a.square (D:=D) fun x _ => by
      rw [abs_of_nonneg (a.range x).1]
      exact (a.range x).2
  have g := slope_sq (z.uniform t)
  have e : rms 1 (deriv (Y t))≤C.toNNReal := by
    simpa using rms_le_bound zero_lt_one g (D:=(C.toNNReal:ℝ)) fun x _ => by
      rw [←Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz (z.uniform t)
  rw [Real.dist_eq,Real.dist_eq,reading,reading,newCurve,newCurve,
    pull_difference a b (z.follows s r) (z.follows t y) i l]
  apply (abs_sub _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (abs_nonneg _))
  rw [add_mul,mul_assoc _ d₁,mul_assoc _ d₂,mul_assoc _ (L:ℝ)]
  apply add_le_add
  · change |Phase.pair 1 _ _-Phase.pair 1 _ _|≤_
    have c := ct_sq (z.curve.space t)
    have d := ct_sq (z.curve.space s)
    rw [Phase.pair_change k c d]
    exact (rms_pair zero_lt_one k (sq_sub c d)).trans
      (mul_le_mul j (z.curve.lip r y) (rms_nonneg _ _) ((rms_nonneg _ _).trans j))
  exact (rms_pair zero_lt_one g (ct_sq ((h.continuous.comp b.cont).sub
    (h.continuous.comp a.cont)))).trans (mul_le_mul e
      ((rms_lip h a.cont b.cont).trans (mul_le_mul_of_nonneg_left (z.phase.lip r y)
        (NNReal.coe_nonneg _))) (rms_nonneg _ _) (NNReal.coe_nonneg _))

theorem lip_diff {H : NNReal} (o : IsOpen I₀) (h : LipschitzOnWith H f I₀) :
    ∀ᵐ s,s∈I₀ → DifferentiableAt ℝ f s := by
  obtain ⟨g,b,q⟩ := h.extend_real
  filter_upwards [(LocAC.lip b).ae] with s j
  intro k
  exact j.congr_of_eventuallyEq (Eventually.mono (o.mem_nhds k : ∀ᶠ x in 𝓝 s,x∈I₀) fun x h => q h)

end Balance
end Material
end Recovery

end

/-! ## Derivative comparison along returning spatial slopes -/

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

def frozenRead (φ A₀ n₀ Z : ℝ → ℝ) (Y A₃ : ℝ → ℝ → ℝ) (t : ℝ) :=
  pair (loadTest φ A₀ n₀) (Y t)-pair (loadTest φ A₀ Z) (A₃ t)

theorem Passage.error (z : Passage T P D C K d₁ d₂ τ Y A₃ N₁ W W₀)
    {H L : NNReal} (h : LipschitzWith H φ) (k : LipschitzWith L (prim φ))
    (l : Function.Periodic φ P) (r : s∈inside T τ) (y : t∈inside T τ) :
    let f := frozenRead φ (A₃ s) (N₁ s) (deriv (Y s)) Y A₃
    |f t-f s-(reading P φ A₃ Y t-reading P φ A₃ Y s)|≤
      (rms 1 (fun x => deriv (Y t) x-deriv (Y s) x)*(L*d₂)+
        (C.toNNReal:ℝ)*H*d₂^2*|t-s|)*|t-s| := by
  have a := z.gauge s r
  have b := z.gauge t y
  have u := slope_sq (z.uniform t)
  have v := slope_sq (z.uniform s)
  let g : ℝ → ℝ := fun x => pulled φ (A₃ t) x-pulled φ (A₃ s) x
  have e : Continuous g := (k.continuous.comp b.cont).sub (k.continuous.comp a.cont)
  have j : ∀ x,|deriv (Y s) x|≤C.toNNReal := fun x => by
    rw [←Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (z.uniform s)
  dsimp only [reading,newCurve,frozenRead]
  rw [pull_difference a b (z.follows s r) (z.follows t y) h.continuous l,
    show ∀ a b c d e : ℝ,a-b-(c-d)-(a-c-e)=e-(b-d) by intros;ring,
    cross_error a.cont b.cont h.continuous v u,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [mul_assoc,mul_assoc]
    exact (rms_pair zero_lt_one (sq_sub u v) (ct_sq e)).trans
      (mul_le_mul_of_nonneg_left ((rms_lip k a.cont b.cont).trans
        (mul_le_mul_of_nonneg_left (z.phase.lip r y) (NNReal.coe_nonneg _))) (rms_nonneg _ _))
  apply (remainder_bound h a.cont b.cont v.1 j).trans
  rw [mul_assoc _ |t-s|,←pow_two,mul_assoc _ (d₂^2),←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rms_nonneg _ _) (z.phase.lip r y) _)
    (by positivity)

theorem compare_derivatives (j : HasDerivAt f a s) (i : DifferentiableAt ℝ g s)
    (u : Tendsto v₀ atTop (𝓝[≠] s)) {w : ℕ → ℝ} (k : Tendsto w atTop (𝓝 0))
    (l : ∀ᶠ n in atTop,|f (v₀ n)-f s-(g (v₀ n)-g s)|≤w n*|v₀ n-s|) :
    HasDerivAt g a s := by
  have e := ((hasDerivAt_iff_tendsto_slope.mp j).comp u).sub
    ((hasDerivAt_iff_tendsto_slope.mp i.hasDerivAt).comp u)
  have p : a-deriv g s=0 := by
    apply tendsto_nhds_unique e
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ k
    filter_upwards [l,u.eventually self_mem_nhdsWithin] with n q d
    have y : v₀ n≠s := d
    simp only [Function.comp_apply,sub_zero,slope_def_field,Real.norm_eq_abs,
      ←sub_div,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr y))).mpr q
  rw [sub_eq_zero.mp p]
  exact i.hasDerivAt

end Balance
end Material
end Recovery

end

/-! ## Cancellation of the common convective term -/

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

def InClock (T : ℝ) (τ f g : ℝ → ℝ) : Prop :=
  (∃ H,LipschitzOnWith H f (inside T τ)) ∧
    ∀ᵐ s ∂clockVol,s∈inside T τ → HasDerivAt f (g s) s

theorem Passage.differentiate (z : Passage T P D C K d₁ d₂ τ Y A₃ N₁ W W₀)
    (p : 0<P) (i : ContDiff ℝ 1 φ) (l : Function.Periodic φ P) :
    InClock T τ (reading P φ A₃ Y) (fun s =>
      W s (loadTest φ (A₃ s) (N₁ s))-W₀ s (loadTest φ (A₃ s) (deriv (Y s)))) := by
  have o := inside_open z.curve.domain
  have g := z.lip p i.continuous l
  refine ⟨g,?_⟩
  obtain ⟨_,r⟩ := g
  obtain ⟨L,k⟩ := primitive_lip p i.continuous l
  obtain ⟨H,h⟩ := periodic_lip p i l
  filter_upwards [z.curve.read,z.phase.read,ae_restrict_of_ae (lip_diff o r),
    ae_restrict_of_ae (slope_return z.uniform z.joint)] with s a b e v
  intro y
  obtain ⟨u,x,w⟩ := v
  have j := i.continuous.comp (z.gauge s y).cont
  have m : Phase.Sq 1 (loadTest φ (A₃ s) (N₁ s)) := sq_ct j (z.gauge s y).square
  have n : Phase.Sq 1 (loadTest φ (A₃ s) (deriv (Y s))) := sq_ct j (slope_sq (z.uniform s))
  have f := ((a y) _ m).sub ((b y) _ n)
  have t := x.mono_right nhdsWithin_le_nhds
  have q : Tendsto (fun j => |u j-s|) atTop (𝓝 0) := by
    simpa using (t.sub (tendsto_const_nhds (x:=s))).abs
  have d := (w.mul_const ((L:ℝ)*d₂)).add (q.const_mul ((C.toNNReal:ℝ)*H*d₂^2))
  rw [zero_mul,mul_zero,add_zero] at d
  apply compare_derivatives f (e y) x d
  filter_upwards [t.eventually (o.mem_nhds y)] with n j
  exact z.error h k l y j

def netRead (φ A₀ n₀ Z R X : ℝ → ℝ) :=
  pair (loadTest φ A₀ n₀) R-pair (loadTest φ A₀ Z) X

theorem cancel_transport :
    flowTest m L₁ Z R (loadTest φ A₀ n₀)-flowTest m L₁ n₀ X (loadTest φ A₀ Z)=
      netRead φ A₀ n₀ Z R X := by
  have e : (fun x => loadTest φ A₀ n₀ x*Z x)=(fun x => loadTest φ A₀ Z x*n₀ x) :=
    funext fun x => mul_right_comm _ _ _
  rw [flowTest,flowTest,e,add_sub_add_left_eq_sub,netRead]

theorem Passage.transport (z : Passage T P D C K d₁ d₂ τ Y A₃ N₁
    (pushed m₁ ν (spatial Y) U) (pushed m₁ ν N₁ J₁))
    (p : 0<P) (i : ContDiff ℝ 1 φ) (l : Function.Periodic φ P) :
    InClock T τ (reading P φ A₃ Y) (fun s =>
      netRead φ (A₃ s) (N₁ s) (deriv (Y s)) (U s) (J₁ s)) := by
  simpa only [pushed,spatial,cancel_transport] using z.differentiate p i l

end Balance
end Material
end Recovery

end

/-! ## The phase transport formula in both coordinates -/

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

def speeds (m₁ τ : ℝ → ℝ) (ν : ℝ → Field → ℝ)
    (Y₁ Y₂ Y U : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (s) :=
  netRead φ (potential m₁ τ ν Y₁ Y₂ s) (densityAt m₁ Y₁ Y₂ s)
    (deriv (Y s)) (U s) (current m₁ τ Y₁ Y₂ s)

def loadOne (m₁ τ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  forceAt m₁ τ Y₁ Y₂ (limit1 m₁ Y₁ Y₂)

def loadTwo (m₁ τ : ℝ → ℝ) (Y₁ Y₂ : ℝ → ℝ → ℝ) :=
  forceAt m₁ τ Y₁ Y₂ (limit2 m₁ Y₁ Y₂)

theorem phase_transport (v₁ : Profile u₁ P τ m₁ Y₁ Y₂) (d : Distribution u₁ τ m₁ ν)
    (i : ContDiff ℝ 1 φ) (l : Function.Periodic φ P) :
    let A := potential m₁ τ ν Y₁ Y₂
    let W := speeds m₁ τ ν Y₁ Y₂
    InClock T τ (reading P φ A (lift Y₁)) (W (lift Y₁) (loadOne m₁ τ Y₁ Y₂) φ) ∧
    InClock T τ (reading P φ A (lift Y₂)) (W (lift Y₂) (loadTwo m₁ τ Y₁ Y₂) φ) := by
  have q := route v₁ d
  have a := potential_channel v₁ d
  have b := fun t (r : t∈inside T τ) => scale_gauge v₁ d r
  have w := Passage.mk (position_channel v₁ q.one) a (joint v₁.one) q.one.space b
    (fun _ r => (follows_both v₁ ν r.1).1)
  have z := Passage.mk (position_channel v₁ q.two) a (joint v₁.two) q.two.space b
    (fun _ r => (follows_both v₁ ν r.1).2)
  exact ⟨w.transport v₁.positive i l,z.transport v₁.positive i l⟩

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Passage.lip
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.lip_diff
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Passage.error
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.compare_derivatives
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Passage.differentiate
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.cancel_transport
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.Passage.transport
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.phase_transport
