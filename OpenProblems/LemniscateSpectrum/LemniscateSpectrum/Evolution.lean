import LemniscateSpectrum.LinearSystems
import LemniscateSpectrum.Comparison
import Mathlib.Analysis.Normed.Operator.Banach

/-! Cauchy data, continuous forcing and the finite boundary map. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

abbrev Data := ℂ × ℂ × ℂ × ℂ

namespace Jet

def data (X : Jet) (x : ℝ) : Data := (X.f x,X.y x,X.h x,X.j x)

/-- Only the second derivative is omitted from the matching data. -/
def boundary (P : ℝ) (ζ : ℂ) (X : Jet) : Data :=
  (X.y 0,X.f P - ζ*X.f 0,X.y P - ζ*X.y 0,X.j P - ζ*X.j 0)

theorem boundary_lin (P : ℝ) (ζ : ℂ) (X Y : Jet) (a b : ℂ) :
    boundary P ζ (X.lin Y a b) = a • boundary P ζ X + b • boundary P ζ Y := by
  ext <;> simp only [boundary,lin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] <;> try ring

end Jet

namespace Cell
variable {P : ℝ} (C : Cell P)

def tail (w : ℂ) (t : ℝ) (x : Data) : ℂ :=
  (-45*(C.U t:ℂ)*x.2.2.1 - 75/2*(C.W t:ℂ)*x.2.1 -
    (69/2+45/2*(C.U t:ℂ)^2+w)*x.1)/4

def system (w : ℂ) (t : ℝ) : Data →L[ℝ] Data :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun x : Data => (x.2.1,x.2.2.1,x.2.2.2,C.tail w t x)
       map_add' := by
         intro a b
         simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq,tail]
         exact ⟨trivial,trivial,trivial,by ring⟩
       map_smul' := by
         intro a b
         simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd, Prod.smul_mk,Prod.mk.injEq,
           tail,Complex.real_smul]
         exact ⟨trivial,trivial,trivial,by ring⟩ } : Data →ₗ[ℝ] Data)

theorem sys_cont : Continuous (Function.uncurry C.system) := by
  have u := continuous_iff_continuousAt.mpr fun x => (C.U_rate x).continuousAt
  have d := continuous_iff_continuousAt.mpr fun x => (C.W_rate x).continuousAt
  rw [continuous_clm_apply]
  intro x
  change Continuous (fun z : ℂ × ℝ => (x.2.1,x.2.2.1,x.2.2.2,C.tail z.1 z.2 x))
  unfold tail
  fun_prop

theorem sys_time (w : ℂ) : Continuous (C.system w) :=
  C.sys_cont.comp (f := fun x : ℝ => (w,x)) (continuous_const.prodMk continuous_id)

variable {C} {w : ℂ} {X Y : Jet}

theorem Equation.evolves (e : C.Equation X w) (s : X.Smooth) (x : ℝ) (hx : x ∈ Icc 0 P) :
    HasDerivAt X.data (C.system w x (X.data x)) x := by
  have k := e x hx
  have eq : X.l x = C.tail w x (X.data x) := by
    unfold op at k
    simp only [tail, Jet.data]
    linear_combination -(1/4:ℂ)*k
  exact (s.df x).prodMk ((s.dy x).prodMk ((s.dh x).prodMk ((s.dj x).congr_deriv eq)))

theorem Equation.unique (e : C.Equation X w) (p : C.Equation Y w) (s : X.Smooth) (r : Y.Smooth)
    (m : X.data 0 = Y.data 0) : EqOn X.data Y.data (Icc 0 P) :=
  LinearODE.unique (C.sys_time w) (e.evolves s) (p.evolves r) m

theorem Equation.initial_zero (e : C.Equation X w) (s : X.Smooth)
    (k : X.data 0 = 0) : ∀ x ∈ Icc (0:ℝ) P, X.data x = 0 := by
  have z (x : ℝ) (_ : x ∈ Icc (0:ℝ) P) : HasDerivAt (fun _ => (0:Data)) (C.system w x 0) x := by
    rw [map_zero];exact hasDerivAt_const _ _
  have h := LinearODE.unique (C.sys_time w) (e.evolves s) z k
  exact fun _ hx => h hx

end Cell

end

section

namespace Cell
variable {P : ℝ} (C : Cell P)

def force (a : ℂ) : Data := (0,0,0,-a/4)

/-- One extra constant coordinate implements a continuous inhomogeneous term. -/
def block (w : ℂ) (H : ℝ → ℂ) (t : ℝ) : (Data × ℝ) →L[ℝ] (Data × ℝ) :=
  ((C.system w t).comp (ContinuousLinearMap.fst ℝ Data ℝ) +
   (ContinuousLinearMap.snd ℝ Data ℝ).smulRight (force (H t))).prod 0

theorem block_apply (w : ℂ) (H : ℝ → ℂ) (t : ℝ) (v : Data × ℝ) :
    C.block w H t v = (C.system w t v.1 + v.2 • force (H t), (0:ℝ)) := rfl

theorem force_cont : Continuous force := by unfold force; fun_prop

variable {D : Type} [TopologicalSpace D] {a : D → ℂ} {F : D → ℝ → ℂ}

theorem block_cont (ha : Continuous a) (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p : D × ℝ => C.block (a p.1) (F p.1) p.2) := by
  rw [continuous_clm_apply]
  intro v
  have T := C.sys_cont.comp ((ha.comp (continuous_fst (Y:=ℝ))).prodMk continuous_snd)
  have vH : Continuous (fun p : D × ℝ => force (F p.1 p.2)) := force_cont.comp hF
  simp only [block_apply]
  exact ((T.clm_apply (continuous_const (y:=v.1))).add ((continuous_const (y:=v.2)).smul vH)).prodMk (continuous_const (y:=(0:ℝ)))

variable (w : ℂ) {H : ℝ → ℂ}

theorem block_time (h : Continuous H) : Continuous (C.block w H) := by
  rw [continuous_clm_apply]
  intro v
  simp only [block_apply]
  exact (((C.sys_time w).clm_apply (continuous_const (y:=v.1))).add
    ((continuous_const (y:=v.2)).smul (force_cont.comp h))).prodMk (continuous_const (y:=(0:ℝ)))

def path (H : ℝ → ℂ) (v : Data) (t : ℝ) : Data :=
  (LinearODE.solution (C.block w H) (v,1) t).1

variable (v : Data)

theorem path_start (h : Continuous H) : C.path w H v 0 = v :=
  congrArg Prod.fst (LinearODE.initial (v,(1:ℝ)) (C.block_time w h))

theorem path_rate (h : Continuous H) (t : ℝ) : HasDerivAt (C.path w H v)
    (C.system w t (C.path w H v t) + force (H t)) t := by
  let X := LinearODE.solution (C.block w H) (v,1)
  have d (x) : HasDerivAt X (C.system w x (X x).1 + (X x).2 • force (H x), (0:ℝ)) x :=
    LinearODE.evolves _ (C.block_time w h) x
  have e (x) : HasDerivAt (fun s => (X s).2) (0:ℝ) x :=
    (ContinuousLinearMap.snd ℝ Data ℝ).hasFDerivAt.comp_hasDerivAt x (d x)
  have u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => e x) (intervalIntegrable_const (a:=0) (b:=t) (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at u
  have k : (X t).2 = 1 :=
    (sub_eq_zero.mp u.symm).trans (congrArg Prod.snd (LinearODE.initial (v,(1:ℝ)) (C.block_time w h)))
  apply ((ContinuousLinearMap.fst ℝ Data ℝ).hasFDerivAt.comp_hasDerivAt t (d t)).congr_deriv
  change C.system w t (X t).1 + (X t).2 • force (H t) = _
  rw [k,one_smul]
  rfl

theorem path_cont (ha : Continuous a)
    (hF : Continuous (Function.uncurry F)) {b : D → Data} (hb : Continuous b) :
    Continuous (fun p : D × ℝ => C.path (a p.1) (F p.1) (b p.1) p.2) := by
  exact (LinearODE.continuous_family (B:=fun q => C.block (a q) (F q))
    (C.block_cont ha hF) (hb.prodMk (continuous_const (y:=(1:ℝ))))).fst

end Cell

end

section

namespace Jet
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → A × B} {p : A × B} {x : ℝ}

theorem deriv1 (d : HasDerivAt f p x) : HasDerivAt (fun t => (f t).1) p.1 x :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivAt x d

theorem deriv2 (d : HasDerivAt f p x) : HasDerivAt (fun t => (f t).2) p.2 x :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivAt x d
end Jet

namespace Cell
variable {P : ℝ} (C : Cell P) (w : ℂ) (H : ℝ → ℂ) (v : Data)

def ivp : Jet where
  f x := (C.path w H v x).1
  y x := (C.path w H v x).2.1
  h x := (C.path w H v x).2.2.1
  j x := (C.path w H v x).2.2.2
  l x := C.tail w x (C.path w H v x) + -(H x)/4

theorem ivp_data (t : ℝ) : (C.ivp w H v).data t = C.path w H v t := rfl

theorem ivp_op (x : ℝ) : C.op (C.ivp w H v) x = w * (C.ivp w H v).f x + H x := by
  simp only [op,ivp,tail]
  ring

theorem homogeneous : C.Equation (C.ivp w 0 v) w :=
  fun x _ => by rw [ivp_op,Pi.zero_apply,add_zero]

variable {H}

theorem ivp_zero (h : Continuous H) : (C.ivp w H v).data 0 = v := C.path_start w v h

theorem ivp_smooth (h : Continuous H) : (C.ivp w H v).Smooth := by
  have d (t : ℝ) : HasDerivAt (C.path w H v)
      ((C.ivp w H v).y t,(C.ivp w H v).h t,(C.ivp w H v).j t,(C.ivp w H v).l t) t := by
    apply (C.path_rate w v h t).congr_deriv
    change ((C.path w H v t).2.1,(C.path w H v t).2.2.1,(C.path w H v t).2.2.2,
      C.tail w t (C.path w H v t)) + force (H t) = _
    simp only [force,Prod.mk_add_mk,add_zero]
    rfl
  refine ⟨fun t => Jet.deriv1 (d t),fun t => Jet.deriv1 (Jet.deriv2 (d t)),
    fun t => Jet.deriv1 (Jet.deriv2 (Jet.deriv2 (d t))),
    fun t => Jet.deriv2 (Jet.deriv2 (Jet.deriv2 (d t))),?_⟩
  have cp : Continuous (C.path w H v) := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have a := continuous_iff_continuousAt.mpr fun x => (C.U_rate x).continuousAt
  have b := continuous_iff_continuousAt.mpr fun x => (C.W_rate x).continuousAt
  simp only [ivp,tail]
  fun_prop

end Cell

end

section

namespace Jet
variable {D : Type} [TopologicalSpace D] {P : ℝ} {X Y : D → Jet} {α β : D → ℂ}

def Family (X : D → Jet) := Continuous (fun p : D × ℝ => (X p.1).data p.2)

theorem Family.eval (h : Family X) (x : ℝ) :
    Continuous (fun t => (X t).data x) := Continuous.comp (f:=fun t => (t,x)) h
      (continuous_id.prodMk continuous_const)

theorem Family.values (h : Family X) : Continuous (fun p : D × ℝ => (X p.1).f p.2) :=
  Continuous.fst h

theorem constant {J : Jet} (s : J.Smooth) : Family (fun _ : D => J) := by
  have e := s.cf.prodMk (s.cy.prodMk (s.ch.prodMk s.cj))
  exact e.comp continuous_snd

theorem Family.lin (h : Family X) (k : Family Y) (a : Continuous α) (b : Continuous β) :
    Family (fun t => (X t).lin (Y t) (α t) (β t)) := by
  have e : Continuous (fun p : D × ℝ =>
      α p.1 • (X p.1).data p.2 + β p.1 • (Y p.1).data p.2) :=
    ((a.comp continuous_fst).smul h).add ((b.comp continuous_fst).smul k)
  exact e

theorem Family.edge (h : Family X) (P : ℝ) (a : Continuous α) :
    Continuous (fun t => (X t).boundary P (α t)) := by
  have p := h.eval P
  have q := h.eval 0
  exact q.snd.fst.prodMk ((p.fst.sub (a.mul q.fst)).prodMk
    ((p.snd.fst.sub (a.mul q.snd.fst)).prodMk (p.snd.snd.snd.sub (a.mul q.snd.snd.snd))))

theorem Family.gap (h : Family X) (P : ℝ) (a : Continuous α) :
    Continuous (fun t => (X t).jump P (α t)) :=
  (a.star.mul (h.eval P).snd.snd.fst).sub (h.eval 0).snd.snd.fst

variable {E : Type} [TopologicalSpace E]

theorem Family.comp (h : Family X) {g : E → D} (c : Continuous g) : Family (fun t => X (g t)) :=
  Continuous.comp (f:=fun p : E × ℝ => (g p.1,p.2)) h
    ((c.comp continuous_fst).prodMk continuous_snd)

end Jet

end

section

namespace Jet
variable {P : ℝ} {X Y : Jet}

theorem boundary_eq (p : 0 < P) (ζ : ℂ) (e : EqOn X.data Y.data (Icc 0 P)) :
    X.boundary P ζ = Y.boundary P ζ := by
  let L := fun a b : Data => (a.2.1,b.1 - ζ*a.1,b.2.1 - ζ*a.2.1,b.2.2.2 - ζ*a.2.2.2)
  exact congrArg₂ L (e (left_mem_Icc.mpr p.le)) (e (right_mem_Icc.mpr p.le))

theorem boundary_zero {ζ : ℂ} (e : X.boundary P ζ = 0) :
    X.y 0 = 0 ∧ X.Matches P ζ := by
  have eq : X.y 0 = 0 ∧ X.f P - ζ*X.f 0 = 0 ∧ X.y P - ζ*X.y 0 = 0 ∧
      X.j P - ζ*X.j 0 = 0 := by
    change X.boundary P ζ = (0,0,0,0) at e
    simpa only [boundary,Prod.mk.injEq] using e
  exact ⟨eq.1,sub_eq_zero.mp eq.2.1,sub_eq_zero.mp eq.2.2.1,sub_eq_zero.mp eq.2.2.2⟩

theorem data_lin (X Y : Jet) (a b : ℂ) (x : ℝ) :
    (X.lin Y a b).data x = a • X.data x + b • Y.data x := rfl
end Jet

theorem real_scale (r : ℝ) (v : Data) : (r:ℂ) • v = r • v := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [Prod.smul_fst,Prod.smul_snd,Complex.real_smul,smul_eq_mul]

namespace Cell
variable {P : ℝ} (C : Cell P) (ζ w : ℂ)

def shootMap (v : Data) : Data := (C.ivp w 0 v).boundary P ζ

theorem shootMap_lin (a b : ℂ) (u v : Data) :
    C.shootMap ζ w (a • u + b • v) = a • C.shootMap ζ w u + b • C.shootMap ζ w v := by
  unfold shootMap
  rw [←Jet.boundary_lin]
  have h : C.Equation ((C.ivp w 0 u).lin (C.ivp w 0 v) a b) w := by
    intro x hx
    rw [C.op_lin,C.homogeneous w u x hx,C.homogeneous w v x hx]
    simp only [Jet.lin]; ring
  apply Jet.boundary_eq C.pos
  apply (C.homogeneous _ _).unique h (C.ivp_smooth _ _ continuous_zero)
    ((C.ivp_smooth _ _ continuous_zero).lin (C.ivp_smooth _ _ continuous_zero) _ _)
  rw [Jet.data_lin,C.ivp_zero _ _ continuous_zero,C.ivp_zero _ _ continuous_zero,
    C.ivp_zero _ _ continuous_zero]

def gate : Data →L[ℝ] Data :=
  LinearMap.toContinuousLinearMap
    ({ toFun := C.shootMap ζ w
       map_add' := by
         intro a b
         simpa only [one_smul] using C.shootMap_lin ζ w 1 1 a b
       map_smul' := by
         intro a b
         simpa only [real_scale, zero_smul,add_zero,RingHom.id_apply] using
           C.shootMap_lin ζ w a 0 b b } : Data →ₗ[ℝ] Data)

theorem gate_apply (v : Data) :
    C.gate ζ w v = (C.ivp w 0 v).boundary P ζ := rfl

end Cell

end

section

namespace Cell
variable {P : ℝ} (C : Cell P) {ζ w : ℂ}

theorem gate_kernel (u : ‖ζ‖ = 1) (hw : -(7/2) < w.re) {v : Data}
    (e : C.gate ζ w v = 0) : v = 0 := by
  rw [gate_apply] at e
  obtain ⟨y,m⟩ := Jet.boundary_zero e
  have s := C.ivp_smooth w v continuous_zero
  have a : C.State ζ w (C.ivp w 0 v) := ⟨s,m,C.homogeneous _ _⟩
  obtain ⟨b,c,d,f,_⟩ := s.zero C.pos (a.trivial u hw y) 0 (left_mem_Icc.mpr C.pos.le)
  have eq : (C.ivp w 0 v).data 0 = 0 := by simp only [Jet.data,b,c,d,f];rfl
  exact (C.ivp_zero w v continuous_zero).symm.trans eq

theorem gate_unit (u : ‖ζ‖ = 1) (hw : -(7/2) < w.re) : IsUnit (C.gate ζ w) := by
  have inj : Function.Injective (C.gate ζ w) := fun x y e =>
    sub_eq_zero.mp (C.gate_kernel u hw (by rw [map_sub,e,sub_self]))
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨inj,
    (LinearMap.injective_iff_surjective (f:=(C.gate ζ w).toLinearMap)).mp inj⟩

theorem reach (u : ‖ζ‖ = 1) (hw : -(7/2) < w.re) (d : Data) :
    C.gate ζ w (Ring.inverse (C.gate ζ w) d) = d := by
  rw [←mul_apply_eq_comp, Ring.mul_inverse_cancel _ (C.gate_unit u hw),
    one_apply_eq_self]

variable {D : Type} [TopologicalSpace D]
    {z a : D → ℂ} {b : D → Data} {F : D → ℝ → ℂ}

theorem family_ivp (ha : Continuous a) (hF : Continuous (Function.uncurry F)) (hb : Continuous b) :
    Jet.Family (fun t => C.ivp (a t) (F t) (b t)) :=
  C.path_cont ha hF hb

theorem family_zero (ha : Continuous a) (hb : Continuous b) :
    Jet.Family (fun t => C.ivp (a t) 0 (b t)) :=
  C.family_ivp (F:=fun _ => 0) ha continuous_zero hb

theorem gate_cont (hz : Continuous z) (ha : Continuous a) :
    Continuous (fun t => C.gate (z t) (a t)) := by
  rw [continuous_clm_apply]
  intro v
  exact (C.family_zero ha (continuous_const (y:=v))).edge P hz

theorem inverse_cont (hz : Continuous z) (ha : Continuous a)
    (u : ∀ t, ‖z t‖ = 1) (hw : ∀ t, -(7/2) < (a t).re) :
    Continuous (fun t => Ring.inverse (C.gate (z t) (a t))) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have c : ContinuousAt Ring.inverse (C.gate (z t) (a t)) := by
    obtain ⟨v,hv⟩ := C.gate_unit (u t) (hw t)
    rw [← hv]
    exact NormedRing.inverse_continuousAt v
  exact c.comp (f:=fun q => C.gate (z q) (a q)) (C.gate_cont hz ha).continuousAt

end Cell

end

end LemniscateSpectrum
