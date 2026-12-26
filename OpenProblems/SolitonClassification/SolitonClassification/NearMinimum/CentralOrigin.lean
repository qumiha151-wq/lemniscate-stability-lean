import SolitonClassification.NearMinimum.HalfWaveZeros

/-! # The shooting origin and the intrinsic central mark agree modulo a period -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace NearMinimum

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}

theorem low_return (f : Narrow p C) (j : x∈Ico p.o (p.o+p.c.period))
    (h : Radius.stress p.c x<raise p) :
    atSlow p x ∈ Icc (rightTime p C) (p.length-leftTime p C) := by
  have a := p.Ap
  have m := duration_positive f.toStage (e:=-1) (by norm_num)
  have l := duration_positive f.toStage (e:=1) (by norm_num)
  change 0<leftTime p C at m
  change 0<rightTime p C at l
  have i := (Excess.Cut.disjoint f.toStage rfl h).resolve_left
    (by linarith only [j.1,mul_pos a m])
  have k := (Excess.Cut.disjoint f.toStage (mark_periodic p p.o).symm h).resolve_right
    (by linarith only [j.2,mul_pos a l])
  rw [mem_Icc,atSlow,Profile.length,le_div_iff₀ a,div_le_iff₀ a,sub_mul,
    div_mul_cancel₀ _ a.ne']
  exact ⟨by linarith only [i],by linarith only [k]⟩

theorem core_of_slow (i : atSlow p x∈Icc (parameter (-1) start)
    (parameter 1 start+p.length)) : x∈core p := by
  rw [mem_Icc,atSlow,Profile.length,le_div_iff₀ p.Ap,div_le_iff₀ p.Ap,add_mul,
    div_mul_cancel₀ _ p.Ap.ne'] at i
  change p.arcAt (parameter (-1) start)≤x ∧ x≤p.arcAt (parameter 1 start)+p.c.period
  unfold Profile.arcAt
  constructor <;> linarith only [i.1,i.2]

end Radial

end

/-! ## Only the middle of the limiting return can approach the origin -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}

theorem small_center (g : Vanishing P) (d : Short P Y W)
    (h : ∀ᶠ n in atTop, Narrow (P n) C) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ t∈Icc (rightTime (P n) C) ((P n).length-leftTime (P n) C),
      ‖(P n).slow.Y t‖≤M/(P n).A →
      t∈Icc (parameter (-1) start) (parameter 1 start+(P n).length) := by
  have z := g.critical
  apply on_intervals (z.duration_limit h (e:=1) (by norm_num))
    (z.leading.sub (z.duration_limit h (e:=-1) (by norm_num)))
  intro φ m t j y _ k
  have c : t∈Icc halfTime (halfTime+2*D) := by
    rw [mem_Icc,minLength] at j
    exact ⟨j.1,by linarith only [j.2]⟩
  by_cases e : t=halfTime+D
  · have i : parameter (-1) start<t := by
      unfold parameter;linarith only [e,mul_lt_mul_of_pos_left start_big D_pos]
    have o : t<parameter 1 start+minLength := by
      unfold parameter minLength;linarith only [e,mul_lt_mul_of_pos_left start_big D_pos]
    filter_upwards [k.eventually_const_lt i,k.eventually_lt
      ((z.leading.comp m).const_add (parameter 1 start)) o] with n a b
    exact fun _ => ⟨a.le,b.le⟩
  have u : 0<‖Y t‖ := by
    rw [(d.back t c).1,norm_mul,d.peak,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm e))
  have a := ((d.conv.pos t).comp (m.prodMk k)).norm
  have b := (z.high.comp m).const_div_atTop M
  filter_upwards [b.eventually_lt a u] with n l
  exact fun i => False.elim (l.not_ge i)

end Radial

end

/-! ## The central mark agrees modulo the period with the shooting origin -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}

def Pinned (p : Profile) (x : ℝ) := ∀ s, jet p (x+s)=jet p s

theorem origin_shift (p : Profile) :
    ∃ x∈Ico p.o (p.o+p.c.period), Pinned p x ∧ p.X x=p.X 0 := by
  let F := fun t => (p.X t, fun s => jet p (t+s))
  have a : Function.Periodic p.X p.c.period := p.c.lowBendingCurve.curve_periodic
  have b : Function.Periodic F p.c.period := by
    intro t
    unfold F
    rw [a]
    congr 1
    funext s
    rw [add_right_comm,jet_periodic]
  obtain ⟨x,i,h⟩ := b.exists_mem_Ico p.c.period_pos 0 p.o
  refine ⟨x,i,fun s => ?_,congrArg Prod.fst h.symm⟩
  simpa only [F,zero_add] using congrFun (congrArg Prod.snd h.symm) s

theorem Pinned.data (h : Pinned p x) :
    p.orbit.G x=p.orbit.G 0 ∧ Radius.stress p.c x=Radius.stress p.c 0 := by
  have a := h 0
  rw [add_zero] at a
  have k : p.c.k x=p.c.k 0 := congrFun a 0
  have v : p.c.v x=p.c.v 0 := congrFun a 1
  exact ⟨congrFun a 3,by rw [Radius.stress,Radius.stress,k,v]⟩

theorem pinned (g : MarkedReturn P Y W y)
    (a : ∀ᶠ n in atTop, (P n).orbit.G 0=0 ∧ ‖(P n).X 0‖≤M ∧ Radius.stress (P n).c 0≤M) :
    ∀ᶠ n in atTop, Pinned (P n) (y n) := by
  obtain ⟨C,b⟩ := g.small.critical.narrow.exists
  have l : Tendsto (fun n => raise (P n)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp g.small.high
  filter_upwards [a,b,l.eventually (eventually_gt_atTop M),small_center g.small g.short b M,
    only_mark g.small] with n i k t h w
  obtain ⟨x,j,z,r⟩ := origin_shift (P n)
  have u := low_return k j (z.data.2.trans_lt (i.2.2.trans_lt t))
  have v : Mark (P n) x := by
    refine ⟨core_of_slow (h _ u ?_),z.data.1.trans i.1⟩
    change ‖(P n).X ((P n).arcAt _)/((P n).A:ℂ)‖≤_
    rw [inverse,r,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (P n).Ap]
    exact div_le_div_of_nonneg_right i.2.1 (P n).Ap.le
  rw [w.unique (g.mark n) v]
  exact z

end Radial

end

/-! ## Express the selected count in coordinates based at the shooting origin -/

section
open Excess Excess.Local Excess.Winding Spiral
namespace Radial
variable {p : Profile} {P : ℕ → Profile} {Y W : ℝ → ℂ} {φ : ℕ → ℕ} {y u j : ℕ → ℝ}
variable {x s t a b e R M ε C q σ τ : ℝ} {v : Vector4}

def betweenCuts (p : Profile) (a b : ℝ) :=
  Ioo a (p.c.period-b) ∩ {s | p.c.k s=0}

theorem count_at_origin (h : Pinned p x) (u j : ℝ) :
    number p u j = (betweenCuts p (run p x 1 u) (run p x (-1) j)).ncard := by
  rw [number,interval_eq p x]
  let F := fun s => x+s-p.c.period
  have i (s : ℝ) : p.c.k (F s)=p.c.k s := by
    have w : p.c.k (x+s)=p.c.k s := congrFun (h s) 0
    rw [←p.c.periodic_k (F s)]
    unfold F
    rw [sub_add_cancel,w]
  have b : BijOn F (betweenCuts p (run p x 1 u) (run p x (-1) j))
      (Ioo (x+run p x 1 u-p.c.period) (x-run p x (-1) j) ∩ {s | p.c.k s=0}) := by
    refine ⟨?_,fun s _ t _ e => by unfold F at e;linarith only [e],?_⟩
    · rintro s ⟨⟨l,r⟩,k⟩
      refine ⟨⟨?_,?_⟩,(i s).trans k⟩ <;> unfold F <;> linarith only [l,r]
    rintro s ⟨⟨l,r⟩,k⟩
    let t := s+p.c.period-x
    have e : F t=s := by unfold F t;ring
    exact ⟨t,⟨⟨by unfold t;linarith only [l],by unfold t;linarith only [r]⟩,
      (i t).symm.trans ((congrArg p.c.k e).trans k)⟩,e⟩
  exact b.ncard_eq.symm

theorem earlier_cut (c : Cut p x e q s) (a : 0≤R) (b : q≤|coord (scaled p x e R)|) :
    s≤R := le_of_not_gt fun l => b.not_gt (c.prior R ⟨a,l⟩)

end Radial

end

end NearMinimum

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.low_return
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.small_center
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.pinned
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.count_at_origin
#print axioms ClosedSimilarity.Limits.NearMinimum.Radial.earlier_cut
