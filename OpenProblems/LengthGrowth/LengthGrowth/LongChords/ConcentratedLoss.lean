import LengthGrowth.LongChords.UniformBoxes

/-! # Control of concentrated loss by a bounded correction -/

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

theorem rem_joint (a : Continuous (Function.uncurry Y₁)) (b : Continuous (Function.uncurry Y₂))
    (κ h : ℝ) :
    Continuous (fun z : ℝ × ℝ => remainder κ (Y₁ z.1) (Y₂ z.1) h z.2) := by
  have i {E : Type} [TopologicalSpace E] {t r x : E → ℝ}
      (u : Continuous t) (v : Continuous r) (w : Continuous x) :
      Continuous (fun y => bare κ (Y₁ (t y)) (Y₂ (t y)) (r y) (x y)) := by
    have s := u.prodMk (w.add v)
    have d := u.prodMk w
    exact (((((a.comp s).sub (a.comp d)).pow 2).add (((b.comp s).sub (b.comp d)).pow 2)).add
      ((continuous_const.mul v).pow 2)).sqrt.sqrt
  have v : Continuous (fun z : ℝ × ℝ => prim (bare κ (Y₁ z.1) (Y₂ z.1) h) z.2) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f:=fun t => bare κ (Y₁ t) (Y₂ t) h) (i continuous_fst continuous_const continuous_snd)
  have u : Continuous (fun z : ℝ × ℝ => prim (endpoints κ (Y₁ z.1) (Y₂ z.1) z.2) h) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun z : ℝ × ℝ => endpoints κ (Y₁ z.1) (Y₂ z.1) z.2)
        ((i continuous_fst.fst continuous_snd continuous_fst.snd).add
          (i continuous_fst.fst continuous_snd (continuous_fst.snd.sub continuous_snd))) continuous_const
  have j : Continuous (fun z : ℝ × ℝ => (z.1,z.2-h)) :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  apply ((v.sub (v.comp j)).sub u).congr
  intro z
  have l : LocInt (bare κ (Y₁ z.1) (Y₂ z.1) h) := fun x y =>
    (bare_fix (a.comp (continuous_const.prodMk continuous_id))
      (b.comp (continuous_const.prodMk continuous_id)) κ h).intervalIntegrable x y
  rw [remainder,back_eq l]
  rfl

theorem remainder_ct (d : Slice C X V) (κ h) : Continuous (remainder κ X V h) :=
  (rem_joint (Y₁:=fun _ => X) (Y₂:=fun _ => V) (d.one.continuous.comp continuous_snd)
    (d.two.continuous.comp continuous_snd) κ h).comp ((continuous_const (y:=0)).prodMk continuous_id)

theorem field_lim {ι : Type*} {p : Filter ι} {F : ι → ℝ → ℝ}
    (r : ∀ i,Continuous (F i)) (a : Continuous g)
    (s : TendstoUniformlyOn F g p (Icc 0 1)) :
    Tendsto (fun i => field (F i)) p (𝓝 (field g)) := by
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  apply Metric.tendstoUniformly_iff.mpr
  intro δ z
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp s _ z] with n j
  intro x
  rw [field_eq a.continuousOn,field_eq (r n).continuousOn]
  exact j _ x.2

def blend (L₁ : Field → ℝ) (χ f : ℝ → ℝ) := L₁ (field χ*field f)

theorem blend_derivative (u : Positive B L₁) (χ : ℝ → ℝ)
    (a : ∀ t,Continuous (F t)) (b : Continuous g)
    (s : TendstoUniformlyOn (fun t w => slope (fun r => F r w) h t) g (𝓝[≠] h) (Icc 0 1)) :
    HasDerivAt (fun t => blend L₁ χ (F t)) (blend L₁ χ g) h := by
  have c (t) : Continuous (fun w => slope (fun r => F r w) h t) := by
    simp only [slope_def_field]
    exact ((a t).sub (a h)).div_const _
  have r := field_lim c b s
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply ((u.ct.tendsto _).comp (r.const_mul (field χ))).congr'
  apply Eventually.of_forall
  intro t
  have e : field (fun w => slope (fun r => F r w) h t)=(t-h)⁻¹ • (field (F t)-field (F h)) := by
    ext w
    erw [field_eq (c t).continuousOn,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
      field_eq (a t).continuousOn,field_eq (a h).continuousOn,smul_eq_mul,inv_mul_eq_div]
    exact slope_def_field _ _ _
  simp only [Function.comp_apply,e]
  simp only [mul_smul_comm,mul_sub,u.scale,u.sub,blend,slope_def_field,
    inv_mul_eq_div,sub_div]

end Balance
end Material
end Recovery

end

/-! ## Sign, bound and logarithmic derivative of the correction -/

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

def credit (κ : ℝ) (X V χ : ℝ → ℝ) (L₁ : Field → ℝ) (h) :=
  blend L₁ χ (remainder κ X V h)/(h*√h)

theorem credit_eq (d : Slice C X V) (κ χ L₁ h) (p : Positive B L₁) :
    credit κ X V χ L₁ h=blend L₁ χ (correction κ X V h) := by
  have e := remainder_ct d κ h
  have i : field (correction κ X V h)=(h*√h)⁻¹ • field (remainder κ X V h) := by
    ext x
    erw [field_eq (e.div_const (h*√h)).continuousOn,ContinuousMap.smul_apply,field_eq e.continuousOn,
      smul_eq_mul,inv_mul_eq_div]
  rw [credit,blend,blend,i,mul_smul_comm,p.scale,inv_mul_eq_div]

theorem credit_deriv (d : Slice C X V) (k : 0<κ) (p : 0<h) (u : Positive B L₁) (χ) :
    HasDerivAt (credit κ X V χ L₁)
      ((blend L₁ χ (remSpeed κ X V h)/√h-3/2*credit κ X V χ L₁ h)/h) h := by
  have a := blend_derivative u χ (remainder_ct d κ) (remSpeed_ct d k p) (remainder_limit d k p)
  have s := Real.sqrt_pos.mpr p
  have b : HasDerivAt (fun t => t*√t) (3/2*√h) h := by
    have r := (hasDerivAt_id' h).mul ((hasDerivAt_id' h).sqrt p.ne')
    have e : 3/2*√h=1*√h+h*(1/(2*√h)) := by
      field_simp
      nlinarith only [Real.sq_sqrt p.le]
    rw [e]
    exact r
  have e : (blend L₁ χ (remSpeed κ X V h)/√h-3/2*credit κ X V χ L₁ h)/h=
      (blend L₁ χ (remSpeed κ X V h)*(h*√h)-blend L₁ χ (remainder κ X V h)*(3/2*√h))/
        (h*√h)^2 := by
    unfold credit
    field_simp
  rw [e]
  exact a.div b (mul_pos p s).ne'

theorem credit_paid (d : Slice C X V) (k : 0<κ) (p : 0<h) (u : Positive B L₁) (χ) :
    h*deriv (credit κ X V χ L₁) h=
      blend L₁ χ (remSpeed κ X V h)/√h-3/2*credit κ X V χ L₁ h := by
  rw [(credit_deriv d k p u χ).deriv,mul_div_cancel₀ _ p.ne']

theorem blend_size (u : Positive B L₁) (b : 0≤B) (χ) (a : Continuous f)
    (n : 0≤D) (i : ∀ x∈Icc 0 1,|f x|≤D) :
    |blend L₁ χ f|≤B*‖field χ‖*D := by
  have y : ‖field f‖≤D := ((field f).norm_le n).mpr fun x => by
    rw [Real.norm_eq_abs,field_eq a.continuousOn]
    exact i _ x.2
  rw [mul_assoc]
  exact (u.bound _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left y (norm_nonneg _))) b)

theorem credit_sign (d : Slice C X V) (p : 0<h) (u : Positive B L₁)
    (i : Continuous χ) (n : ∀ x,0≤χ x) (κ) :
    credit κ X V χ L₁ h≤0 := by
  have r : field χ*field (remainder κ X V h)≤0 := by
    intro x
    change field χ x*field (remainder κ X V h) x≤0
    rw [field_eq i.continuousOn,field_eq (remainder_ct d κ h).continuousOn]
    exact mul_nonpos_of_nonneg_of_nonpos (n _) (remainder_nonpos d p _ _)
  have e : L₁ 0=0 := by simpa using u.scale 0 1
  exact div_nonpos_of_nonpos_of_nonneg ((u.mono r).trans_eq e) (by positivity)

theorem credit_bound (d : Slice C X V) (p : 0<h) (u : Positive B L₁)
    (b : 0≤B) (χ κ) : |credit κ X V χ L₁ h|≤B*‖field χ‖*(2*roof C κ) := by
  have a : 0≤2*roof C κ := mul_nonneg (by norm_num) (shell_nonneg _ _ _)
  rw [credit_eq d _ _ _ _ u]
  apply blend_size u b _ ((remainder_ct d κ h).div_const _) a
  intro x _
  have e := correction_range d p κ x
  exact abs_le.mpr ⟨e.1,e.2.trans a⟩

end Balance
end Material
end Recovery

end

/-! ## Comparison and scale-independent cost of the correction -/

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

def scaleBound (C κ : ℝ) := (C+C+κ)/√κ+roof C κ
def bill (C κ B : ℝ) (χ : ℝ → ℝ) :=
  B*‖field χ‖*scaleBound C κ+3/2*(B*‖field χ‖*(2*roof C κ))

theorem speed_cost (d : Slice C X V) (k : 0<κ) (p : 0<h) (w) :
    |remSpeed κ X V h w|≤√h*scaleBound C κ := by
  have c : |back h (speedBare κ X V h) w|≤(C+C+κ)/√(κ*h)*|w-(w-h)| := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [bare_deriv d k p] with x i
    intro _
    rw [Real.norm_eq_abs]
    exact le_of_tendsto' (hasDerivAt_iff_tendsto_slope.mp i).abs (fun t => bare_slope_cap d k p t x)
  apply (abs_sub _ _).trans
  apply (add_le_add c (bare_cap d p.le κ w)).trans
  rw [sub_sub_cancel,abs_of_pos p,Real.sqrt_mul k.le,scaleBound,mul_add]
  apply le_of_eq
  have r := Real.sqrt_pos.mpr p
  have e := Real.sqrt_pos.mpr k
  congr 1
  field_simp
  rw [Real.sq_sqrt p.le]

theorem credit_speed_bound (d : Slice C X V) (k : 0<κ) (p : 0<h) (u : Positive B L₁)
    (b : 0≤B) (χ) :
    |h*deriv (credit κ X V χ L₁) h|≤bill C κ B χ := by
  rw [credit_paid d k p u,bill]
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [abs_div,abs_of_pos (Real.sqrt_pos.mpr p),div_le_iff₀ (Real.sqrt_pos.mpr p)]
    have a : 0≤scaleBound C κ :=
      add_nonneg (div_nonneg (add_nonneg (add_nonneg d.cap d.cap) k.le) (Real.sqrt_nonneg _))
        (shell_nonneg _ _ _)
    rw [mul_assoc (B*‖field χ‖),mul_comm (scaleBound C κ)]
    exact blend_size u b _ (remSpeed_ct d k p) (by positivity) (fun _ _ => speed_cost d k p _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2)]
  exact mul_le_mul_of_nonneg_left (credit_bound d p u b _ _) (by norm_num)

theorem remSpeed_ge (d : Slice C X V) (k : 0<κ) (p : 0<h) (w) :
    √h*excess κ h (fun _ => 1) X V w≤remSpeed κ X V h w := by
  rw [excess,mul_sub,edge,one_mul,remSpeed,bare_scale κ X V w p]
  apply sub_le_sub _ le_rfl
  unfold packet back
  rw [←intervalIntegral.integral_const_mul]
  have i := sample_int k (continuous_const (y:=(1:ℝ))) d.one d.two h
  exact intervalIntegral.integral_mono_on (sub_le_self w p.le) ((i _ _).const_mul _)
    (bare_speed_int d k p _ _) (fun x _ => bare_speed_ge k p _ _ x)

end Balance
end Material
end Recovery

end

/-! ## Freezing a Lipschitz test on a shrinking chord -/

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

theorem sample_mul (κ h χ X V x) :
    sample κ h χ X V x=χ x*sample κ h (fun _ => 1) X V x := by
  simp only [sample,momentum,one_mul]
  ring

theorem sample_one_cap (d : Slice C X V) (k : 0<κ) (p : 0<h) (x) :
    |sample κ h (fun _ => 1) X V x|≤C/√κ/h := by
  have r := Real.sqrt_pos.mpr k
  have a (a b : ℝ) {f} (j : LipschitzWith C.toNNReal f) :
      |sensitivity κ a b*deriv f (x+h)|≤1/(2*√κ)*C := by
    rw [abs_mul]
    exact mul_le_mul (sensitivity_bound k _ _) (short_deriv d.cap j _) (abs_nonneg _) (by positivity)
  simp only [sample,momentum,one_mul,abs_div,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ p.le
  apply (abs_add_le _ _).trans
  apply (add_le_add (a _ _ d.one) (a _ _ d.two)).trans
  apply le_of_eq
  field_simp
  ring

theorem packet_error (d : Slice C X V) (k : 0<κ) (p : 0<h)
    {L : NNReal} (e : LipschitzWith L χ) (w) :
    |excess κ h χ X V w-χ w*excess κ h (fun _ => 1) X V w|≤L*(C/√κ)*h := by
  let f := sample κ h χ X V
  let g := sample κ h (fun _ => 1) X V
  have a : LocInt f := sample_int k e.continuous d.one d.two h
  have b : LocInt g := sample_int k continuous_const d.one d.two h
  have z : excess κ h χ X V w-χ w*excess κ h (fun _ => 1) X V w=
      ∫ x in w-h..w,f x-χ w*g x := by
    rw [intervalIntegral.integral_sub (a _ _) ((b _ _).const_mul _),intervalIntegral.integral_const_mul]
    simp only [f,g,excess,packet,back,edge,one_mul]
    ring
  rw [z,←Real.norm_eq_abs]
  have j : ‖∫ x in w-h..w,f x-χ w*g x‖≤L*(C/√κ)*|w-(w-h)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x t
    rw [uIoc_of_le (sub_le_self _ p.le)] at t
    have v := e.dist_le_mul x w
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.2)] at v
    have r : |χ x-χ w|≤L*h := v.trans
      (mul_le_mul_of_nonneg_left (by linarith only [t.1]) L.coe_nonneg)
    have i : f x=χ x*g x := sample_mul κ h χ X V x
    rw [Real.norm_eq_abs,i,←sub_mul,abs_mul]
    apply (mul_le_mul r (sample_one_cap d k p x) (abs_nonneg _) (by positivity)).trans
    apply le_of_eq
    rw [mul_assoc,mul_div_cancel₀ _ p.ne']
  rwa [sub_sub_cancel,abs_of_pos p] at j

end Balance
end Material
end Recovery

end

/-! ## The concentrated positive term is controlled by the logarithmic derivative -/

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

theorem excess_ct (d : Slice C X V) (k : 0<κ) (i : Continuous χ) (h) :
    Continuous (excess κ h χ X V) :=
  (packet_ct k i d.one d.two h).sub (edge_ct i d.one.continuous d.two.continuous κ h)

theorem positive_error (p : Positive B L₁) (a : Continuous f)
    (e : ∀ x∈Icc 0 1, f x≤D) (z : 0≤D) : L₁ (field f)≤D*B := by
  have u : field f≤D • (1:Field) := by
    intro x
    change field f x≤D*1
    rw [field_eq a.continuousOn,mul_one]
    exact e _ x.property
  have v : |L₁ 1|≤B := by simpa using p.bound 1
  exact (p.mono u).trans ((p.scale _ _).trans_le
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans v) z))

theorem local_cost (d : Slice C X V) (k : 0<κ) (p : 0<h) (u : Positive B L₁)
    {L : NNReal} (e : LipschitzWith L χ) (n : ∀ x,0≤χ x) :
    L₁ (field (excess κ h χ X V))≤h*deriv (credit κ X V χ L₁) h+
      (L*(C/√κ)*h)*B := by
  have i := e.continuous
  let f := excess κ h χ X V
  let g := remSpeed κ X V h
  have a : Continuous f := excess_ct d k i h
  have z : Continuous g := remSpeed_ct d k p
  have r := Real.sqrt_pos.mpr p
  have v : field f-(√h)⁻¹ • (field χ*field g)=field (fun x => f x-χ x*g x/√h) := by
    ext x
    erw [ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,field_eq a.continuousOn,
      field_eq i.continuousOn,field_eq z.continuousOn,
      field_eq (a.sub ((i.mul z).div_const _)).continuousOn,smul_eq_mul,inv_mul_eq_div]
    rfl
  have y : L₁ (field f)-blend L₁ χ g/√h≤L*(C/√κ)*h*B := by
    rw [blend,div_eq_inv_mul,←u.scale,←u.sub,v]
    apply positive_error u (a.sub ((i.mul z).div_const _)) _ (by have := d.cap; positivity)
    intro x _
    apply le_trans _ ((le_abs_self _).trans (packet_error d k p e x))
    apply sub_le_sub le_rfl
    rw [le_div_iff₀ r,mul_assoc,mul_comm _ (√h)]
    exact mul_le_mul_of_nonneg_left (remSpeed_ge d k p x) (n x)
  rw [credit_paid d k p u]
  apply (sub_le_iff_le_add'.mp y).trans
  apply add_le_add _ le_rfl
  unfold g
  linarith only [credit_sign d p u i n κ]

end Balance
end Material
end Recovery

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.rem_joint
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remainder_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.field_lim
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.blend_derivative
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_eq
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_deriv
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_paid
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.blend_size
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_sign
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.speed_cost
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.credit_speed_bound
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.remSpeed_ge
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sample_mul
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.sample_one_cap
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.packet_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.excess_ct
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.positive_error
#print axioms LengthGrowth.LongChords.Recovery.Material.Balance.local_cost
