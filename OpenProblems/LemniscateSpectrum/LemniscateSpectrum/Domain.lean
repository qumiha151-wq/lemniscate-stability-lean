import LemniscateSpectrum.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Identification of the operator graph with its usual periodic H⁴ realization. -/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ContDiff ComplexConjugate
namespace LemniscateSpectrum
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

section

namespace Periodic
variable {L : ℝ}

theorem primitive_ae (H : Space L) (p : 0 < L) :
    ∀ᵐ t ∂measure L, HasDerivWithinAt (primitive H) (H t) (Icc 0 L) t := by
  have a : IntervalIntegrable H volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le p.le).mpr ((Lp.memLp H).integrable (by norm_num))
  have b := a.ae_hasDerivAt_integral
  rw [uIcc_of_le p.le] at b
  have e := primitive_on (H:=H) (g:=H) EventuallyEq.rfl
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [b] with t h
  intro ht
  exact (h ht 0 (left_mem_Icc.mpr p.le)).hasDerivWithinAt.congr (fun _ hx => e hx) (e ht)

theorem primitive_inj {H K : Space L} (p : 0 < L)
    (h : EqOn (primitive H) (primitive K) (Icc 0 L)) : H = K := by
  apply Lp.ext
  filter_upwards [primitive_ae H p,primitive_ae K p,
    ae_restrict_mem (μ:=volume) (s:=Icc 0 L) measurableSet_Icc] with t a b ht
  have d := uniqueDiffOn_Icc p t ht
  exact ((a.congr (f₁:=primitive K) (fun _ hx => (h hx).symm) (h ht).symm).derivWithin d).symm.trans
    (b.derivWithin d)

theorem cont_equal {f g : ℝ → ℂ} (p : 0 < L)
    (a : ContinuousOn f (Icc 0 L)) (b : ContinuousOn g (Icc 0 L))
    (h : f =ᵐ[measure L] g) : EqOn f g (Icc 0 L) := by
  obtain ⟨u,c,e⟩ := extend_on p.le (a.sub b)
  have k : u =ᵐ[measure L] 0 := by
    filter_upwards [h,ae_restrict_mem (μ:=volume) (s:=Icc 0 L) measurableSet_Icc] with t ht q
    rw [e q,Pi.sub_apply,ht,sub_self];rfl
  exact fun x hx => sub_eq_zero.mp ((e hx).symm.trans (ae_zero c p k x hx))

theorem deriv_equal {f g v w : ℝ → ℂ} (p : 0 < L)
    (d : ∀ t ∈ Icc 0 L, HasDerivWithinAt f (v t) (Icc 0 L) t)
    (e : ∀ t ∈ Icc 0 L, HasDerivWithinAt g (w t) (Icc 0 L) t)
    (h : EqOn f g (Icc 0 L)) : EqOn v w (Icc 0 L) := by
  intro t ht
  have k := uniqueDiffOn_Icc p t ht
  exact (((d t ht).congr (f₁:=g) (fun _ hx => (h hx).symm) (h ht).symm).derivWithin k).symm.trans
    ((e t ht).derivWithin k)

end Periodic

end

section

open Periodic
namespace Cell
variable {L : ℝ} {f H K : Space L} {U V : Trace}

/-- The usual one-dimensional integral realization of periodic H⁴.
No equation or spectral parameter is part of this domain. -/
structure H4 (f H : Space L) (U : Trace) : Prop where
  cont : ContinuousOn U (Icc 0 L)
  periodic : U L = U 0
  value : ⇑f =ᵐ[Periodic.measure L] (fun t => (U t).1)
  df : ∀ t ∈ Icc 0 L, HasDerivWithinAt (fun x => (U x).1) (U t).2.1 (Icc 0 L) t
  dy : ∀ t ∈ Icc 0 L, HasDerivWithinAt (fun x => (U x).2.1) (U t).2.2.1 (Icc 0 L) t
  dh : ∀ t ∈ Icc 0 L, HasDerivWithinAt (fun x => (U x).2.2.1) (U t).2.2.2 (Icc 0 L) t
  dj : ∀ t ∈ Icc 0 L, (U t).2.2.2 = (U 0).2.2.2 + primitive H t

theorem H4.unique (a : H4 f H U) (b : H4 f K V) (p : 0 < L) :
    EqOn U V (Icc 0 L) ∧ H = K := by
  have e := cont_equal p a.cont.fst b.cont.fst (a.value.symm.trans b.value)
  have y := deriv_equal p a.df b.df e
  have h := deriv_equal p a.dy b.dy y
  have j := deriv_equal p a.dh b.dh h
  refine ⟨fun t ht => Prod.ext (e ht) (Prod.ext (y ht) (Prod.ext (h ht) (j ht))),
    primitive_inj p ?_⟩
  intro t ht
  have v : (U t).2.2.2 = (V t).2.2.2 := j ht
  have u : (U 0).2.2.2 = (V 0).2.2.2 := j (left_mem_Icc.mpr p.le)
  rw [a.dj t ht,b.dj t ht,u] at v
  exact add_left_cancel v

theorem integral_characterization {g F : ℝ → ℂ} {R : Space L} (c : ContinuousOn g (Icc 0 L))
    (h : ⇑R =ᵐ[Periodic.measure L] g) :
    (∀ t ∈ Icc 0 L, HasDerivWithinAt F (g t) (Icc 0 L) t) ↔
    (∀ t ∈ Icc 0 L, F t = F 0 + primitive R t) := by
  constructor
  · intro d t ht
    have a : ContinuousOn F (Icc 0 L) := fun x hx => (d x hx).continuousWithinAt
    have b : Icc 0 t ⊆ Icc 0 L := fun x hx => ⟨hx.1,hx.2.trans ht.2⟩
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (a.mono b)
      (f':=g) (fun x hx => (d x (b (Ioo_subset_Icc_self hx))).hasDerivAt
        (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2)))
      ((c.mono b).intervalIntegrable_of_Icc ht.1)
    have k : primitive R t = F t - F 0 := (primitive_on h ht).trans e
    rw [k];abel
  · intro e t ht
    exact ((primitive_derivative c h t ht).const_add (F 0)).congr e (e t ht)

end Cell

end

section

namespace Periodic
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s : Set ℝ} {x : ℝ} {u : ℝ → A × B} {v : A × B}

theorem left (h : HasDerivWithinAt u v s x) :
    HasDerivWithinAt (fun t => (u t).1) v.1 s x :=
  (ContinuousLinearMap.fst ℝ A B).hasFDerivAt.comp_hasDerivWithinAt x h

theorem right (h : HasDerivWithinAt u v s x) :
    HasDerivWithinAt (fun t => (u t).2) v.2 s x :=
  (ContinuousLinearMap.snd ℝ A B).hasFDerivAt.comp_hasDerivWithinAt x h
end Periodic

open Periodic
namespace Cell
variable {P L : ℝ} {C : Cell P} {w : ℂ} {U : Trace} {f H K : Space L}

theorem tail_cont (C : Cell P) (w : ℂ) (s : ContinuousOn U (Icc (0:ℝ) L)) :
    ContinuousOn (fun t => C.tail w t (U t)) (Icc 0 L) :=
  ((C.sys_time w).continuousOn.clm_apply s).snd.snd.snd

theorem coordinates (U : Trace) (H : Space L) : (fun t => U t - force (primitive H t)) =
    fun t => ((U t).1,(U t).2.1,(U t).2.2.1,(U t).2.2.2+(1/4:ℂ)*primitive H t) := by
  funext t
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [force,Prod.fst_sub,Prod.snd_sub,sub_zero]
  ring

theorem last_trace (e : ⇑(K+(1/4:ℂ) • H) =ᵐ[Periodic.measure L]
    (fun t => C.tail w t (U t))) (s : ContinuousOn U (Icc (0:ℝ) L)) :
    (∀ t ∈ Icc 0 L, HasDerivWithinAt (fun x => (U x).2.2.2+(1/4:ℂ)*primitive H x)
      (C.tail w t (U t)) (Icc 0 L) t) ↔
    (∀ t ∈ Icc 0 L, (U t).2.2.2 = (U 0).2.2.2 + primitive K t) := by
  rw [integral_characterization (C.tail_cont w s) e]
  simp only [primitive_zero,primitive_add,primitive_smul,mul_zero,add_zero,←add_assoc,
    add_left_inj]

theorem domain_iff (a : ⇑f =ᵐ[Periodic.measure L] fun t => (U t).1)
    (e : ⇑(K+(1/4:ℂ) • H) =ᵐ[Periodic.measure L] (fun t => C.tail w t (U t))) :
    C.Weak w H U ↔ H4 f K U := by
  constructor
  · intro u
    have d := u.ode
    rw [coordinates] at d
    exact ⟨u.cont,u.seam,a,fun t ht => Periodic.left (d t ht),
      fun t ht => Periodic.left (Periodic.right (d t ht)),
      fun t ht => Periodic.left (Periodic.right (Periodic.right (d t ht))),
      (last_trace e u.cont).mp (fun t ht =>
        Periodic.right (Periodic.right (Periodic.right (d t ht))))⟩
  · intro u
    refine ⟨⟨u.cont,?_⟩,u.periodic⟩
    rw [coordinates]
    exact fun t ht => (u.df t ht).prodMk ((u.dy t ht).prodMk
      ((u.dh t ht).prodMk ((last_trace e u.cont).mpr u.dj t ht)))

end Cell

end

section

open Periodic
namespace Cell
variable {P L : ℝ} {C : Cell P} {w : ℂ} {U : Trace} {f H K : Space L}

def action (C : Cell P) (U : Trace) (K : Space L) (t : ℝ) : ℂ :=
  -4 * K t - 45 * C.U t * (U t).2.2.1 - 75/2 * C.W t * (U t).2.1 -
    (69/2 + 45/2 * (C.U t:ℂ)^2) * (U t).1

theorem action_iff :
    ⇑H =ᵐ[Periodic.measure L] C.action U K ↔
    ⇑(K+(1/4:ℂ) • H) =ᵐ[Periodic.measure L] (fun t => C.tail 0 t (U t)) := by
  constructor
  · intro h
    filter_upwards [Lp.coeFn_add K ((1/4:ℂ) • H),Lp.coeFn_smul (1/4:ℂ) H,h] with t a b e
    rw [a,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul,e]
    unfold action tail
    ring
  · intro h
    filter_upwards [Lp.coeFn_add K ((1/4:ℂ) • H),Lp.coeFn_smul (1/4:ℂ) H,h] with t a b e
    rw [a,Pi.add_apply,b,Pi.smul_apply,smul_eq_mul] at e
    unfold action
    unfold tail at e
    linear_combination 4*e

theorem represent (C : Cell P) (w : ℂ) (p : 0 < L)
    (s : ContinuousOn U (Icc (0:ℝ) L)) :
    ∃ g : Space L, ⇑g =ᵐ[Periodic.measure L] (fun t => C.tail w t (U t)) := by
  obtain ⟨v,c,e⟩ := extend_on p.le (C.tail_cont w s)
  exact ⟨Periodic.read L c,(read_ae c).trans (ae_restrict_of_forall_mem
    measurableSet_Icc (fun x hx => e hx))⟩

/-- The operator has precisely the usual graph with a periodic H⁴ domain. -/
theorem realization (p : 0 < L) :
    C.Operator f H ↔ ∃ U K, H4 f K U ∧ ⇑H =ᵐ[Periodic.measure L] C.action U K := by
  constructor
  · rintro ⟨V,s,v⟩
    obtain ⟨R,m⟩ := C.represent 0 p s.cont
    let J := R-(1/4:ℂ) • H
    have k : ⇑(J+(1/4:ℂ) • H) =ᵐ[Periodic.measure L] (fun t => C.tail 0 t (V t)) := by
      rw [show J+(1/4:ℂ) • H = R from sub_add_cancel _ _]
      exact m
    exact ⟨_,_,(domain_iff v k).mp s,action_iff.mpr k⟩
  · rintro ⟨V,J,s,v⟩
    exact ⟨_,(domain_iff s.value (action_iff.mp v)).mpr s,s.value⟩

theorem domain_exact (C : Cell P) (p : 0 < L) (f : Space L) :
    (∃ H, C.Operator f H) ↔ ∃ U K, H4 f K U := by
  constructor
  · rintro ⟨H,b⟩
    obtain ⟨V,J,s,_⟩ := (realization p).mp b
    exact ⟨_,_,s⟩
  · rintro ⟨V,J,s⟩
    obtain ⟨R,m⟩ := C.represent 0 p s.cont
    refine ⟨(4:ℂ) • (R-J),(realization p).mpr ⟨V,J,s,action_iff.mpr ?_⟩⟩
    rw [smul_smul,show (1/4:ℂ)*4=1 by norm_num,one_smul,add_sub_cancel]
    exact m

theorem Operator.unique (p : 0 < L) (a : C.Operator f H) (b : C.Operator f K) : H = K := by
  obtain ⟨V,J,s,h⟩ := (realization p).mp a
  obtain ⟨W,I,t,k⟩ := (realization p).mp b
  obtain ⟨e,rfl⟩ := s.unique t p
  apply Lp.ext
  exact h.trans (EventuallyEq.trans (ae_restrict_of_forall_mem measurableSet_Icc
    (fun x hx => by simp only [action,e hx])) k.symm)

end Cell

end

end LemniscateSpectrum
