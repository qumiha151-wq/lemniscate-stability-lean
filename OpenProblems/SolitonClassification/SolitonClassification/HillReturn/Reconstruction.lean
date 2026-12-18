import SolitonClassification.HillReturn.Symmetry

/-! # Building every member of the branch in arclength -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical.Restore
open Phase
variable {r : ℝ} {f : ℝ → Aug}

def model (x : ℝ) (v : State) := decode 1 x v
def U (x : ℝ) (v : State) := Phase.amp v * q x
def V (x : ℝ) (v : State) := Phase.amp v ^ 2 * p x
def error (v : State) := Phase.quart (Phase.amp v)*v.1

theorem position (x v) : model x v =
    (U x v,V x v,v.2.1-U x v^3,v.2.2.1 + U x v*V x v) := by
  simp only [model,decode,U,V,one_mul,Phase.tan]
  change (_,_,_,_ + _ * q x * p x) = _
  congr 1
  ext <;> ring

theorem values (x v) :
    e (model x v) = v.2.1 ∧ d (model x v) = v.2.2.1 ∧ h (model x v) = error v := by
  rw [position]
  simp only [e,d,h,sub_add_cancel,add_sub_cancel_right,true_and]
  have i : Phase.amp v = 1+v.1 := rfl
  unfold U V error Phase.quart
  rw [i]
  linear_combination (1+v.1)^4/2 * energy x

theorem tilt (x v) : Phase.push profile x v = w v.2.2.2 (model x v) := by
  rw [Phase.push,w,(values x v).1]
  rfl

theorem form (x v) : Phase.speed profile x v =
    Phase.amp v + q x*w v.2.2.2 (model x v)/(Phase.amp v)^2 := by
  rw [Phase.speed,tilt]; rfl

theorem regular_smallArc {η : ℝ} (h : 0 < η) :
    ∃ r > 0, ∀ f, Phase.arc profile r f → ∀ x ∈ Icc 0 P,
      Phase.regular profile x (f x).1 ∧ size (model x (f x).1) < η := by
  obtain ⟨r,p,u⟩ := Phase.regular_small profile
  have c : Continuous (fun v : State => max |v.2.1| (max |v.2.2.1| |error v|)) := by
    unfold error Phase.quart Phase.amp;fun_prop
  have z : max |(0:State).2.1| (max |(0:State).2.2.1| |error 0|) < η := by simpa [error] using h
  obtain ⟨δ,d,k⟩ := Metric.mem_nhds_iff.mp (c.continuousAt (x:=(0:State)) (Iio_mem_nhds z))
  refine ⟨min r δ,lt_min p d,fun f a x hx => ?_⟩
  obtain ⟨b,v⟩ := lt_min_iff.mp (a.2 x hx).1
  refine ⟨u _ hx _ b,?_⟩
  rw [size,(values x _).1,(values x _).2.1,(values x _).2.2]
  exact k (by simpa [Metric.mem_ball] using v)

def Z (f : ℝ → Aug) (x : ℝ) := model x (f x).1
def speed (f : ℝ → Aug) (x : ℝ) := Phase.speed profile x (f x).1

structure Leg (η : ℝ) (f : ℝ → Aug) : Prop where
  size_bound : ∀ x ∈ Icc 0 P, size (Z f x) < η
  reg : ∀ x ∈ Icc 0 P, Phase.regular profile x (f x).1
  sol : ∀ x ∈ Icc 0 P, HasDerivAt f (Phase.field profile x (f x).1) x
  initial : (f 0).1.2.2.1 = 0
  pitch : ∀ x ∈ Icc 0 P, (f x).1.2.2.2 = 0
  final : (f P).1.2.2.1 = 0
  angle : (f 0).2 = 0

theorem leg_exists {η : ℝ} (h : 0 < η) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∃ f, Leg η f ∧ (f P).2 = θ := by
  obtain ⟨r,p,m⟩ := regular_smallArc h
  have k : Tendsto (fun t : ℝ => ((0,0,0,t):State)) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun t : ℝ => ((0,0,0,t):State)) by fun_prop).continuousAt
  filter_upwards [k.eventually ((Shooting.coordinate profile).2 r p)] with θ z
  obtain ⟨f,a,v⟩ := z
  change Shooting.conditions P f = (0,0,0,θ) at v
  simp only [Shooting.conditions,Prod.mk.injEq] at v
  exact ⟨f,⟨fun x hx => (m f a x hx).2,fun x hx => (m f a x hx).1,fun x hx => (a.2 x hx).2,
    v.1,fun x hx => (a.pitch hx).trans v.2.1,v.2.2.1,a.1⟩,v.2.2.2⟩

end Physical.Restore

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical.Restore.Leg
variable {η : ℝ} {f : ℝ → Aug} (k : Leg η f) {x : ℝ}
include k

theorem amp_pos (v : x ∈ Icc 0 P) : 0 < Phase.amp (f x).1 := (k.reg x v).1
theorem speed_pos (v : x ∈ Icc 0 P) : 0 < speed f x := (k.reg x v).2

theorem speed_eq (v : x ∈ Icc 0 P) :
    speed f x = Phase.amp (f x).1 + q x*w 0 (Z f x)/(Phase.amp (f x).1)^2 := by
  unfold speed
  rw [form,k.pitch x v]
  rfl

theorem push_eq (v : x ∈ Icc 0 P) : Phase.push profile x (f x).1 = w 0 (Z f x) := by
  rw [tilt,k.pitch x v];rfl

theorem da (v : x ∈ Icc 0 P) :
    HasDerivAt (fun t => Phase.amp (f t).1)
      (-p x*w 0 (Z f x)/(Phase.amp (f x).1 * speed f x)) x := by
  apply ((k.sol x v).hfst.hfst.const_add 1).congr_deriv
  simp only [Phase.field,Phase.rhs,k.push_eq v]
  rfl

theorem du (v : x ∈ Icc 0 P) :
    HasDerivAt (fun t => U t (f t).1) (V x (f x).1 / speed f x) x := by
  apply ((k.da v).mul (dq x)).congr_deriv
  have a := k.amp_pos v
  have b := k.speed_pos v
  unfold V
  field_simp
  rw [k.speed_eq v]
  field_simp
  ring

theorem dv (v : x ∈ Icc 0 P) :
    HasDerivAt (fun t => V t (f t).1) ((-U x (f x).1^3-w 0 (Z f x)) / speed f x) x := by
  apply (((k.da v).pow 2).mul (dp x)).congr_deriv
  have a := k.amp_pos v
  have b := k.speed_pos v
  simp only [U,Pi.pow_apply]
  field_simp
  rw [k.speed_eq v]
  field_simp
  linear_combination -Phase.amp (f x).1 * w 0 (Z f x) * energy x

theorem dp' (v : x ∈ Icc 0 P) :
    HasDerivAt (fun t => (Z f t).2.2.1)
      (-3*(Z f x).1*(Z f x).2.2.2 / speed f x) x := by
  have c : (fun t => (Z f t).2.2.1) =
      (fun t => (f t).1.2.1 - U t (f t).1^3) := by funext t;rw [Z,position]
  rw [c]
  apply ((k.sol x v).hfst.hsnd.hfst.sub ((k.du v).pow 3)).congr_deriv
  simp only [Phase.field,Phase.rhs,Z,position,U,V,speed]
  change -3 * Phase.amp _ * q x * _ / _ - _ = _
  ring

theorem dt (v : x ∈ Icc 0 P) :
    HasDerivAt (fun t => (Z f t).2.2.2) (slope (Z f x) / speed f x) x := by
  have c : (fun t => (Z f t).2.2.2) =
      (fun t => (f t).1.2.2.1 + U t (f t).1*V t (f t).1) := by funext t;rw [Z,position]
  rw [c]
  apply ((k.sol x v).hfst.hsnd.hsnd.hfst.add ((k.du v).mul (k.dv v))).congr_deriv
  have h := (values x (f x).1).2.2
  rw [Physical.h,position] at h
  simp only [Phase.field,Phase.rhs,k.push_eq v]
  change (-Phase.quart _ * _ + U x (f x).1 * _) / speed f x + _ = _
  rw [neg_mul,show Phase.quart (Phase.amp (f x).1)*(f x).1.1 = error (f x).1 by rfl,←h]
  simp only [slope,Z,position]
  ring

theorem derivative (v : x ∈ Icc 0 P) :
    HasDerivAt (Z f) ((speed f x)⁻¹ • motion 0 (Z f x)) x := by
  have a : HasDerivAt (fun t => (Z f t).1) ((Z f x).2.1 / speed f x) x := by
    simp only [Z,position]
    exact k.du v
  have b : HasDerivAt (fun t => (Z f t).2.1)
      ((-(Z f x).1^3-w 0 (Z f x))/speed f x) x := by
    have u := k.dv v
    simp only [Z,position] at u ⊢
    exact u
  apply (a.prodMk (b.prodMk ((k.dp' v).prodMk (k.dt v)))).congr_deriv
  ext <;> simp [motion,div_eq_inv_mul]

end Physical.Restore.Leg

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical.Restore

structure Timer (f : ℝ → Aug) where
  S : ℝ ≃o ℝ
  zero : S 0 = 0
  rate : ∀ x ∈ Icc 0 P, HasDerivAt S (speed f x)⁻¹ x

variable {η : ℝ} {f : ℝ → Aug}

namespace Leg
variable (k : Leg η f)
include k

theorem speed_cont : ContinuousOn (speed f) (Icc 0 P) := by
  intro x hx
  have u := (Phase.speed_smooth profile x (f x).1 (k.amp_pos hx)).continuousAt
  have q : ContinuousAt (fun t => (t,(f t).1)) x :=
    continuousAt_id.prodMk_nhds (k.sol x hx).hfst.continuousAt
  exact (u.comp (f:=fun t => (t,(f t).1)) q).continuousWithinAt

theorem timer : Nonempty (Timer f) := by
  let b := projIcc (0:ℝ) P pos.le
  let g (x : ℝ) := (speed f x)⁻¹
  have c : ContinuousOn g (Icc 0 P) := k.speed_cont.inv₀ (fun _ t => (k.speed_pos t).ne')
  obtain ⟨x,hx,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pos.le) c
  have d : Continuous (fun t => g (b t)) :=
    c.comp_continuous (continuous_subtype_val.comp continuous_projIcc) (fun x => (b x).property)
  obtain ⟨S,a,u⟩ := clock_exists d (inv_pos.mpr (k.speed_pos hx)) (fun t => h (b t).property) 0
  refine ⟨⟨S,a,?_⟩⟩
  intro t ht
  simpa only [g,b,projIcc_of_mem _ ht] using u t

theorem start : joint (Z f 0) ∧ 0 < (Z f 0).1 := by
  have h := k.amp_pos (left_mem_Icc.mpr pos.le)
  simp [Z,position,joint,U,V,p0,q0,k.initial,h]

theorem finish : joint (Z f P) ∧ (Z f P).1 < 0 := by
  have h := k.amp_pos (right_mem_Icc.mpr pos.le)
  simp [Z,position,joint,U,V,pP,qP,k.final,h]

theorem interior {x} (h : x ∈ Ioo 0 P) : (Z f x).2.1 < 0 := by
  simp only [Z,position,V]
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (k.amp_pos (Ioo_subset_Icc_self h))) (decreasing _ h)

end Leg

namespace Timer
variable (T : Timer f)
def trace (s : ℝ) := Z f (T.S.symm s)
def L := T.S P

theorem posL : 0 < T.L := by unfold L; simpa [T.zero] using T.S.strictMono pos
theorem tr_zero : T.trace 0 = Z f 0 := by
  rw [trace,show T.S.symm 0 = 0 from T.S.symm_apply_eq.mpr T.zero.symm]
theorem tr_last : T.trace T.L = Z f P := by simp [L,trace]

theorem range {s} (h : s ∈ Icc 0 T.L) : T.S.symm s ∈ Icc 0 P := by
  have k : T.S.symm 0 = 0 := T.S.symm_apply_eq.mpr T.zero.symm
  exact ⟨k ▸ T.S.symm.monotone h.1,T.S.symm_apply_le.mpr h.2⟩

theorem law (k : Leg η f) {s} (h : s ∈ Icc 0 T.L) :
    HasDerivAt T.trace (motion 0 (T.trace s)) s := by
  have u := T.range h
  have v := HasDerivAt.of_local_left_inverse (T.S.symm.continuous.continuousAt (x:=s))
    (T.rate _ u) (inv_ne_zero (k.speed_pos u).ne') (Eventually.of_forall T.S.apply_symm_apply)
  apply ((k.derivative u).scomp s v).congr_deriv
  rw [inv_inv,smul_inv_smul₀ (k.speed_pos u).ne']
  rfl

theorem passage (k : Leg η f) : Passage T.trace 0 T.L := by
  refine ⟨T.posL,by rw [T.tr_zero];exact k.start.1,by rw [T.tr_zero];exact k.start.2,
    by rw [T.tr_last];exact k.finish.1,by rw [T.tr_last];exact k.finish.2,?_⟩
  intro s hs
  apply k.interior
  have v := T.S.symm.strictMono hs.1
  rw [show T.S.symm 0 = 0 from T.S.symm_apply_eq.mpr T.zero.symm] at v
  exact ⟨v,T.S.symm_apply_lt.mpr hs.2⟩

end Timer
end Physical.Restore

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical.Restore
variable {η : ℝ} {f : ℝ → Aug} {Y : ℝ → Point}
namespace Timer
variable (T : Timer f)

/-- Pull the angular coordinate back to the physical arclength interval. -/
theorem sweep (k : Leg η f) (z : Physical.law 0 Y) (h : EqOn Y T.trace (Icc 0 T.L)) :
    opening Y 0 T.L = (f P).2 := by
  have d (x) (hx : x ∈ uIcc (0:ℝ) P) :
      HasDerivAt (fun t => accumulated Y (T.S t) - meanPart t - (f t).2) 0 x := by
    rw [uIcc_of_le pos.le] at hx
    have u : T.S x ∈ Icc 0 T.L := ⟨T.zero ▸ T.S.monotone hx.1,T.S.monotone hx.2⟩
    have p : Y (T.S x) = Z f x := by rw [h u,trace,T.S.symm_apply_apply]
    have r := Phase.turn_identity profile (k.reg x hx)
    apply ((((z.accumulated_deriv (T.S x)).comp x (T.rate x hx)).sub
      (meanPart_deriv x)).sub (k.sol x hx).hsnd).congr_deriv
    rw [p]
    change Phase.amp (f x).1 * q x / speed f x = q x + _ at r
    simp only [Z,position,U,Phase.field]
    linear_combination r
  have b := intervalIntegral.integral_eq_sub_of_hasDerivAt
    d (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero,T.zero,mean_zero,k.angle,
    show meanPart 0 = 0 by simp [meanPart]] at b
  unfold opening L
  linarith

end Timer

structure Segment (η : ℝ) (F : ℝ → Point) (L : ℝ) : Prop where
  ends : Passage F 0 L
  evolves : ∀ x ∈ Icc 0 L, HasDerivAt F (motion 0 (F x)) x
  close : ∀ x ∈ Icc 0 L, size (F x) < η

theorem Timer.segment (T : Timer f) (k : Leg η f) : Segment η T.trace T.L :=
  ⟨T.passage k,fun _ hx => T.law k hx,fun _ hx => k.size_bound _ (T.range hx)⟩

end Physical.Restore

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

/-- Matching derivatives across a seam, using possibly different local representatives. -/
theorem sew {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G H : ℝ → E} {D : E} {x a b : ℝ}
    (u : a < x) (v : x < b) (f : HasDerivAt F D x) (g : HasDerivAt G D x)
    (l : EqOn H F (Icc a x)) (r : EqOn H G (Icc x b)) :
    HasDerivAt H D x := by
  have e : HasDerivWithinAt H D (Icc a x) x :=
    f.hasDerivWithinAt.congr l (l (right_mem_Icc.mpr u.le))
  have k : HasDerivWithinAt H D (Icc x b) x :=
    g.hasDerivWithinAt.congr r (r (left_mem_Icc.mpr v.le))
  have w := e.union k
  rw [Icc_union_Icc_eq_Icc u.le v.le] at w
  exact w.hasDerivAt (Icc_mem_nhds u v)

namespace Physical

@[simp] theorem size_reflect (y : Point) : size (reflectState y) = size y := by
  have k : d (reflectState y) = -d y := by simp only [d,reflectState];ring
  rw [size,size,k,abs_neg]
  simp only [e,h,reflectState,neg_sq]

namespace Restore.Segment
variable {η L : ℝ} {F : ℝ → Point} (k : Segment η F L)
def pair (F : ℝ → Point) (L x : ℝ) := if x ≤ L then F x else reflectState (F (2*L-x))

theorem left {x : ℝ} (h : x ≤ L) : pair F L x = F x := if_pos h

include k

theorem right {x : ℝ} (h : L ≤ x) : pair F L x = reflectState (F (2*L-x)) := by
  rcases h.eq_or_lt with e|e
  · subst x
    rw [left le_rfl,show 2*L-L=L by ring,reflectState_fixed k.ends.finish]
  exact if_neg e.not_ge

theorem matched : pair F L (2*L) = pair F L 0 := by
  have v := k.ends.ordered
  rw [k.right (by linarith),left v.le,sub_self,reflectState_fixed k.ends.start]

theorem pair_close {x} (h : x ∈ Icc 0 (2*L)) : size (pair F L x) < η := by
  rcases le_total x L with c|c
  · rw [left c]; exact k.close x ⟨h.1,c⟩
  · rw [k.right c,size_reflect]
    exact k.close _ ⟨by linarith [h.2],by linarith⟩

theorem pair_deriv {x} (h : x ∈ Icc 0 (2*L)) :
    HasDerivAt (pair F L) (motion 0 (pair F L x)) x := by
  have l := k.ends.ordered
  have r (t : ℝ) (ht : t ∈ Icc L (2*L)) :
      HasDerivAt (fun t => reflectState (F (2*L-t))) (motion 0 (pair F L t)) t := by
    rw [k.right ht.1]
    exact reverse (k.evolves _ ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  rcases lt_trichotomy x L with c|c|c
  · rw [left c.le]
    apply (k.evolves _ ⟨h.1,c.le⟩).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds c] with t ht
    exact left (le_of_lt ht)
  · subst x
    apply sew (F:=F) (G:=fun t => reflectState (F (2*L-t))) l
      (show L < 2*L by linarith)
    · rw [left le_rfl];exact k.evolves _ (right_mem_Icc.mpr l.le)
    · exact r _ ⟨le_rfl,h.2⟩
    · exact fun _ ht => left ht.2
    · exact fun _ ht => k.right ht.1
  · apply (r _ ⟨c.le,h.2⟩).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds c] with t ht
    exact k.right (le_of_lt ht)

end Restore.Segment
end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
variable {L : ℝ} {G : ℝ → Point}

def tiled (L : ℝ) (G : ℝ → Point) (s : ℝ) := G (s - ⌊s/L⌋*L)

theorem mod_mem (u : 0 < L) (t : ℝ) :
    t - ⌊t/L⌋*L ∈ Ico 0 L := by
  have h := (le_div_iff₀ u).mp (Int.floor_le (t/L))
  have k := (div_lt_iff₀ u).mp (Int.lt_floor_add_one (t/L))
  constructor <;> linarith

theorem tiled_eq (u : 0 < L) (z : G L = G 0) (n : ℤ) (t) (h : t-n*L ∈ Icc 0 L) :
    tiled L G t = G (t-n*L) := by
  rcases h.2.eq_or_lt with k|k
  · have a : ⌊t/L⌋ = n+1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      rw [le_div_iff₀ u,div_lt_iff₀ u]
      constructor <;> linarith
    unfold tiled
    rw [a,k,z,Int.cast_add,Int.cast_one,show t-((n:ℝ)+1)*L=0 by linarith]
  · have a : ⌊t/L⌋ = n := by
      rw [Int.floor_eq_iff,le_div_iff₀ u,div_lt_iff₀ u]
      constructor <;> linarith [h.1]
    rw [tiled,a]

theorem tiled_law (u : 0 < L) (z : G L = G 0)
    (d : ∀ t ∈ Icc 0 L, HasDerivAt G (motion 0 (G t)) t) : law 0 (tiled L G) := by
  intro x
  let n := ⌊x/L⌋
  have e : x-n*L ∈ Ico 0 L := mod_mem u x
  have a : ∃ m : ℤ, x-m*L ∈ Ioc 0 L := by
    rcases e.1.eq_or_lt with j|j
    · refine ⟨n-1,?_⟩
      push_cast
      constructor <;> linarith
    exact ⟨n,j,e.2.le⟩
  obtain ⟨m,h⟩ := a
  have step (i : ℤ) (p : x-i*L ∈ Icc 0 L) :
      HasDerivAt (fun s => G (s-i*L)) (motion 0 (tiled L G x)) x := by
    rw [tiled_eq u z i x p]
    apply ((d _ p).scomp x ((hasDerivAt_id' x).sub_const (i*L))).congr_deriv
    simp
  apply sew (F:=fun t => G (t-m*L)) (G:=fun t => G (t-n*L))
    (show (m:ℝ)*L < x by linarith [h.1]) (show x < n*L+L by linarith [e.2])
    (step m (Ioc_subset_Icc_self h)) (step n (Ico_subset_Icc_self e))
  · intro t ht
    exact tiled_eq u z m t ⟨by linarith [ht.1],by linarith [ht.2,h.2]⟩
  · intro t ht
    exact tiled_eq u z n t ⟨by linarith [ht.1,e.1],by linarith [ht.2]⟩

namespace Restore.Segment
variable {F : ℝ → Point} {η : ℝ} (k : Segment η F L)
include k

theorem extend : ∃ Y, law 0 Y ∧ inside η Y ∧ Passage Y 0 L ∧ EqOn Y F (Icc 0 L) := by
  have u := k.ends.ordered
  have t := mul_pos two_pos u
  let Y := tiled (2*L) (pair F L)
  have e : EqOn Y F (Icc 0 L) := by
    intro x hx
    have c := tiled_eq t k.matched 0 x
      (by simp only [Int.cast_zero,zero_mul,sub_zero];exact ⟨hx.1,by linarith [hx.2]⟩)
    simpa only [Int.cast_zero,zero_mul,sub_zero,left hx.2] using c
  refine ⟨Y,tiled_law t k.matched (fun _ h => k.pair_deriv h),
    fun s => k.pair_close (Ico_subset_Icc_self (mod_mem t s)),?_,e⟩
  have a := e (left_mem_Icc.mpr u.le)
  have b := e (right_mem_Icc.mpr u.le)
  refine ⟨u,a.symm ▸ k.ends.start,?_,b.symm ▸ k.ends.finish,?_,?_⟩
  · rw [a];exact k.ends.positive
  · rw [b];exact k.ends.negative
  · intro x hx
    rw [e (Ioo_subset_Icc_self hx)]
    exact k.ends.interior x hx

end Restore.Segment
end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
open Restore

theorem family {η : ℝ} (h : 0 < η) :
    ∀ᶠ θ : ℝ in 𝓝 0,
      ∃ (Z : ℝ → Point) (L : ℝ), law 0 Z ∧ inside η Z ∧ Passage Z 0 L ∧ opening Z 0 L = θ := by
  filter_upwards [leg_exists h] with θ z
  obtain ⟨f,k,v⟩ := z
  obtain ⟨T⟩ := k.timer
  obtain ⟨Y,a,b,c,d⟩ := (T.segment k).extend
  exact ⟨Y,T.L,a,b,c,(T.sweep k a d).trans v⟩

theorem exactFamily {η : ℝ} (p : 0 < η) (c : classified η) :
    ∀ᶠ θ : ℝ in 𝓝 0, ∃! Z : ℝ → Point, law 0 Z ∧ inside η Z ∧
      ∃ L, Passage Z 0 L ∧ opening Z 0 L = θ := by
  filter_upwards [family p] with θ z
  obtain ⟨Z,L,h,k,a,b⟩ := z
  refine ⟨Z,⟨h,k,L,a,b⟩,?_⟩
  rintro W ⟨g,w,T,d,e⟩
  have j := (c.2 g w d h k a (e.trans b.symm)).1
  funext x
  simpa only [zero_add] using j x

/-- A uniform local classification in physical support coordinates. -/
theorem support_classification :
    ∃ η > 0, classified η ∧
    (∀ᶠ θ : ℝ in 𝓝 0, ∃! Z : ℝ → Point, law 0 Z ∧ inside η Z ∧
      ∃ L, Passage Z 0 L ∧ opening Z 0 L = θ) := by
  obtain ⟨η,p,c⟩ := rigidity
  exact ⟨η,p,c,exactFamily p c⟩

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
open Bernoulli

def lemniscate (x : ℝ) : Point := (q x,p x,-q x^3,q x*p x)

theorem lemniscate_law : law 0 lemniscate := by
  intro x
  have b := (dq x).prodMk ((dp x).prodMk (((dq x).pow 3).neg.prodMk ((dq x).mul (dp x))))
  apply b.congr_deriv
  ext <;> simp [lemniscate,motion,slope,w,e]
  · ring
  · linear_combination (energy x)/2

theorem lemniscate_exact (x) : size (lemniscate x) = 0 := by
  rw [exact_iff]
  simp [lemniscate,e,d,h]
  linarith [energy x]

theorem lemniscate_inside {η : ℝ} (p : 0 < η) : inside η lemniscate :=
  fun x => by rwa [lemniscate_exact]

theorem lemniscate_passage : Passage lemniscate 0 P := by
  refine ⟨pos,?_,?_,?_,?_,decreasing⟩ <;> simp [lemniscate,joint,p0,q0,pP,qP]

theorem lemniscate_opening : opening lemniscate 0 P = 0 := by
  have v : accumulated lemniscate P = 0 := mean_zero
  rw [opening,v]
  simp [accumulated]

theorem classified.zero_member {η : ℝ} (c : classified η) (h : 0 < η)
    {Z : ℝ → Point} {s t : ℝ} (z : law 0 Z) (v : inside η Z) (m : Passage Z s t) :
    opening Z s t = 0 ↔ (∀ x, Z (s+x) = lemniscate x) ∧ t-s = P := by
  constructor
  · intro a
    simpa using c.2 z v m lemniscate_law (lemniscate_inside h) lemniscate_passage
      (a.trans lemniscate_opening.symm)
  · rintro ⟨d,l⟩
    rw [←z.translate_open s t,show translated Z s = lemniscate from funext d,l]
    exact mean_zero

end Physical

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Physical.Restore.leg_exists
#print axioms ClosedSimilarity.HillReturn.Physical.Restore.Leg.derivative
#print axioms ClosedSimilarity.HillReturn.Physical.Restore.Leg.timer
#print axioms ClosedSimilarity.HillReturn.Physical.Restore.Timer.law
#print axioms ClosedSimilarity.HillReturn.Physical.Restore.Timer.sweep
#print axioms ClosedSimilarity.HillReturn.Physical.Restore.Segment.pair_deriv
#print axioms ClosedSimilarity.HillReturn.Physical.Restore.Segment.extend
#print axioms ClosedSimilarity.HillReturn.Physical.support_classification
#print axioms ClosedSimilarity.HillReturn.Physical.classified.zero_member
