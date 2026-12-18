import SolitonClassification.HillReturn.Arclength
import SolitonClassification.HillReturn.Return
import SolitonClassification.HillReturn.Shooting

/-! # Reflection, local rigidity and primitive support periods -/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.HillReturn

namespace Physical
open Metric
variable {a : ℝ} {Z Y : ℝ → Point}

theorem motion_smooth (a) : ContDiff ℝ 1 (motion a) := by unfold motion w e slope; fun_prop

theorem law.unique (f : law a Z) (g : law a Y) {s : ℝ} (e : Z s = Y s) : Z = Y := by
  funext t
  let u := min s t-1
  let v := max s t+1
  have j : s ∈ Ioo u v := by
    unfold u v
    constructor <;> linarith [min_le_left s t,le_max_left s t]
  have k : t ∈ Ioo u v := by
    unfold u v
    constructor <;> linarith [min_le_right s t,le_max_right s t]
  obtain ⟨c,h⟩ := (isCompact_Icc (a:=u) (b:=v)).exists_bound_of_continuousOn f.cont.continuousOn
  obtain ⟨d,l⟩ := (isCompact_Icc (a:=u) (b:=v)).exists_bound_of_continuousOn g.cont.continuousOn
  let B := closedBall (0:Point) (max c d)
  obtain ⟨K,w⟩ := (motion_smooth a).contDiffOn.exists_lipschitzOnWith
    (by simp) (convex_closedBall (0:Point) (max c d)) (isCompact_closedBall _ _)
  apply ODE_solution_unique_of_mem_Ioo (s:=fun _ => B) (v:=fun _ => motion a) (fun _ _ => w) j
    (f:=Z) (g:=Y) _ _ e k
  · intro x hx
    exact ⟨f x,by rw [mem_closedBall,dist_zero_right]
                  exact (h x (Ioo_subset_Icc_self hx)).trans (le_max_left _ _)⟩
  · intro x hx
    exact ⟨g x,by rw [mem_closedBall,dist_zero_right]
                  exact (l x (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)⟩

theorem law.shift (f : law a Z) (s : ℝ) : law a (fun t => Z (s+t)) := by
  intro x
  apply ((f (s+x)).scomp x ((hasDerivAt_id' x).const_add s)).congr_deriv
  simp

theorem law.periodic (f : law a Z) {s t : ℝ} (e : Z t = Z s) :
    Function.Periodic Z (t-s) := by
  have k : Z (t-s+s) = Z s := by simpa
  have w := (f.shift (t-s)).unique f k
  intro x
  rw [add_comm]
  exact congrFun w x

def reflectState (p : Point) : Point := (p.1,-p.2.1,p.2.2.1,-p.2.2.2)
def joint (p : Point) : Prop := p.2.1 = 0 ∧ p.2.2.2 = 0

theorem reflectState_fixed {p : Point} (b : joint p) : reflectState p = p := by
  ext <;> simp [reflectState,b.1,b.2]

@[simp] theorem reflect_twice (p) : reflectState (reflectState p) = p := by simp [reflectState]

theorem reverse {Z : ℝ → Point} {s t : ℝ} (d : HasDerivAt Z (motion 0 (Z (s-t))) (s-t)) :
    HasDerivAt (fun x => reflectState (Z (s-x)))
      (motion 0 (reflectState (Z (s-t)))) t := by
  have u := d.hfst.prodMk (d.hsnd.hfst.neg.prodMk
    (d.hsnd.hsnd.hfst.prodMk d.hsnd.hsnd.hsnd.neg))
  apply (u.scomp t ((hasDerivAt_id' t).const_sub s)).congr_deriv
  ext <;> simp [motion,w,e,slope,reflectState]
  ring

theorem law.reflected (f : law 0 Z) {s : ℝ} (b : joint (Z s)) (x : ℝ) :
    Z (2*s-x) = reflectState (Z x) := by
  have g : law 0 (fun y => reflectState (Z (2*s-y))) := fun t => reverse (f _)
  have e : reflectState (Z (2*s-s)) = Z s := by
    rw [show 2*s-s=s by ring,reflectState_fixed b]
  have k := congrFun (g.unique f e) x
  exact (reflect_twice (Z (2*s-x))).symm.trans (congrArg reflectState k)

theorem law.double (f : law 0 Z) {s t : ℝ} (u : joint (Z s)) (v : joint (Z t)) :
    Function.Periodic Z (2*(t-s)) := by
  intro x
  rw [show x+2*(t-s) = 2*t-(2*s-x) by ring,f.reflected v,f.reflected u,reflect_twice]

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical
namespace Clock
variable {a : ℝ} {Z : ℝ → Point} {b : Good a Z} {r : ℝ} (C : Clock b)

def fits (r : ℝ) : Prop := ∀ i x, x ∈ Icc 0 P → ‖C.state i x‖ < r

theorem fits_arc (h : C.fits r) (i) : Phase.arc profile r (C.piece i) :=
  ⟨by simp [piece,theta,meanPart],fun x hx => ⟨h i x hx,C.piece_deriv i x⟩⟩

def chain (h : C.fits r) : Chains.Chain profile r Frame where
  next := Frame.perm
  f := C.piece
  piece := C.fits_arc h
  matchEnd i := by
    change encode i.sign a (Z (C.S (i.start+P))) =
      Phase.flip (encode i.advance.sign a (Z (C.S (i.start+P+0))))
    rw [add_zero,encode_same]
  A := |a|
  amount i := by
    change |i.sign*a|=|a|
    rw [abs_mul,i.abs_sign,one_mul]

theorem seam_joint (i : Frame) (h : (C.state i 0).2.2.1 = 0) :
    joint (Z (C.S i.start)) := by
  have k := C.read_v i 0
  rw [p0,mul_zero,point,add_zero] at k
  change d (Z (C.S (i.start+0))) = 0 at h
  rw [add_zero,d,k,mul_zero,sub_zero] at h
  exact ⟨k,h⟩

theorem conditions (v : a = 0) (j : ∀ i, joint (Z (C.S (Frame.start i)))) :
    Shooting.conditions P (C.piece Frame.base) =
      (0,0,0,accumulated Z (C.S P) - accumulated Z (C.S 0)) := by
  have u : joint (Z (C.S 0)) := j Frame.base
  have l : joint (Z (C.S P)) := by simpa [Frame.base,Frame.advance] using j Frame.base.advance
  simp [Shooting.conditions,piece,state,encode,point,theta,Frame.base,v,d,u.1,u.2,l.1,l.2,mean_zero]

theorem confined (Q : ∀ (B : Chains.Chain profile r Frame), B.A = 0 ∧ ∀ i, B.d i = 0)
    (h : C.fits r) : a = 0 ∧ ∀ i : Frame, joint (Z (C.S i.start)) := by
  obtain ⟨v,k⟩ := Q (C.chain h)
  exact ⟨abs_eq_zero.mp v,fun i => C.seam_joint i (k i)⟩

end Clock

theorem clocks {r : ℝ} (p : 0 < r) :
    ∃ η > 0, ∀ {a Z}, law a Z → inside η Z →
      ∃ b : Good a Z, ∃ C : Clock b, C.fits r := by
  obtain ⟨η,u,k⟩ := prepare p
  refine ⟨η,u,?_⟩
  intro a Z z h
  obtain ⟨b,v,j⟩ := k _ _ z h
  obtain ⟨C⟩ := b.clock
  exact ⟨b,C,fun i _ _ => encode_small i v (j _).1 (j _).2⟩

/-- Both the pitching and the reversing defects vanish on the original
complete support trajectory. -/
theorem confinement {s : ℝ} (v : 0 < s) :
    ∃ η > 0, ∀ {a Z}, law a Z → inside η Z →
      a = 0 ∧ ∃ b : Good a Z, ∃ C : Clock b, C.fits s ∧
        ∀ i : Frame, joint (Z (C.S i.start)) := by
  obtain ⟨r,h,q⟩ := Chains.bounded_rigidity profile
  obtain ⟨η,u,k⟩ := clocks (lt_min h v)
  refine ⟨η,u,?_⟩
  intro a Z z w
  obtain ⟨b,C,j⟩ := k z w
  obtain ⟨e,m⟩ := C.confined (r:=r) (fun B => ⟨(q B).1,(q B).2.1⟩)
    (fun i x hx => (lt_min_iff.mp (j i x hx)).1)
  exact ⟨e,b,C,fun i x hx => (lt_min_iff.mp (j i x hx)).2,m⟩

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical

/-- Intrinsic arclength boundaries, recognizable without a lifted phase. -/
structure Passage (Z : ℝ → Point) (s t : ℝ) : Prop where
  ordered : s < t
  start : joint (Z s)
  positive : 0 < (Z s).1
  finish : joint (Z t)
  negative : (Z t).1 < 0
  interior : ∀ x ∈ Ioo s t, (Z x).2.1 < 0

def opening (Z : ℝ → Point) (s t : ℝ) := accumulated Z t - accumulated Z s
def translated (Z : ℝ → Point) (s : ℝ) := fun t => Z (s+t)

variable {Z : ℝ → Point} {a s t u : ℝ}

theorem Passage.endpoint (p : Passage Z s t) {u : ℝ} (h : s < u)
    (k : ∀ x ∈ Ioo s u, (Z x).2.1 < 0) (v : (Z u).2.1 = 0) : t = u := by
  rcases lt_trichotomy t u with e|e|e
  · exact False.elim ((k t ⟨p.ordered,e⟩).ne p.finish.1)
  · exact e
  · exact False.elim ((p.interior u ⟨h,e⟩).ne v)

theorem Passage.move (p : Passage Z s t) : Passage (translated Z s) 0 (t-s) := by
  refine ⟨sub_pos.mpr p.ordered,by simpa [translated] using p.start,
    by simpa [translated] using p.positive,by simpa [translated] using p.finish,
    by simpa [translated] using p.negative,fun x hx => p.interior _ ?_⟩
  constructor <;> linarith [hx.1,hx.2]

theorem law.translate_open (z : law a Z) (s t : ℝ) :
    accumulated (translated Z s) (t-s) = opening Z s t := by
  have k := intervalIntegral.integral_comp_add_left (a:=0) (b:=t-s) (fun x => (Z x).1) s
  rw [add_sub_cancel,add_zero] at k
  unfold opening accumulated translated
  rw [k]
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (z.cont.fst.intervalIntegrable 0 s) (z.cont.fst.intervalIntegrable s t))

namespace Clock
variable {b : Good a Z} (C : Clock b)

theorem shape :
    C.S 0 < C.S P ∧ 0 < (Z (C.S 0)).1 ∧ (Z (C.S P)).1 < 0 ∧
      (Z (C.S P)).2.1 = 0 ∧ ∀ x ∈ Ioo (C.S 0) (C.S P), (Z x).2.1 < 0 := by
  have u (x) : (Z (C.S x)).1 = q x * rad (Z (C.S x)) :=
    (div_eq_iff (b.pos _).ne').mp (C.first x)
  have v (x) : (Z (C.S x)).2.1 = p x * rad (Z (C.S x))^2 :=
    (div_eq_iff (pow_ne_zero 2 (b.pos _).ne')).mp (C.next x)
  refine ⟨C.S.strictMono pos,?_,?_,?_,?_⟩
  · rw [u,q0,one_mul]; exact b.pos _
  · rw [u,qP,neg_one_mul]; exact neg_neg_of_pos (b.pos _)
  · rw [v,pP,zero_mul]
  · rintro x hx
    obtain ⟨x,rfl⟩ := C.S.surjective x
    rw [v]
    exact mul_neg_of_neg_of_pos (decreasing _ ⟨C.S.lt_iff_lt.mp hx.1,C.S.lt_iff_lt.mp hx.2⟩)
      (sq_pos_of_pos (b.pos _))

theorem passage (j : ∀ i : Frame, joint (Z (C.S i.start))) : Passage Z (C.S 0) (C.S P) := by
  obtain ⟨u,v,n,_,k⟩ := C.shape
  exact ⟨u,j Frame.base,v,by simpa [Frame.base,Frame.advance] using j Frame.base.advance,n,k⟩

theorem displayed (p : Passage Z (C.S 0) (C.S P)) (h : a = 0) :
    Shooting.conditions P (C.piece Frame.base) = (0,0,0,opening Z (C.S 0) (C.S P)) := by
  simp [Shooting.conditions,piece,state,encode,point,theta,Frame.base,h,d,
    p.start.1,p.start.2,p.finish.1,p.finish.2,mean_zero,opening]

end Clock
end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical
variable {a : ℝ} {Z : ℝ → Point} {s t : ℝ}

theorem Good.based (b : Good a Z) (u : 0 < (Z 0).1) (p' : (Z 0).2.1 = 0) :
    ∃ C : Clock b, C.S 0 = 0 := by
  have x : X (Z 0) = 1 := by
    have r : rad (Z 0) = (Z 0).1 := by
      have e := fourth (Z 0)
      rw [p'] at e
      norm_num at e
      exact (pow_left_inj₀ (b.pos 0).le u.le (by decide : (4:ℕ) ≠ 0)).mp e
    rw [X,r,div_self u.ne']
  have y : Y (Z 0) = 0 := by rw [Y,p',zero_div]
  obtain ⟨F,v,d⟩ := clock_exists b.cnu (by norm_num : (0:ℝ)<1/2) (fun t => (b.low t).le) 0
  have k := b.lift F d (by rw [v,x,q0]) (by rw [v,y,p0])
  have g : ∀ x, X (Z (F.symm x)) = q x := fun x => by rw [(k _).1,F.apply_symm_apply]
  have h : ∀ x, Y (Z (F.symm x)) = p x := fun x => by rw [(k _).2,F.apply_symm_apply]
  exact ⟨⟨F.symm,inv_clock d b.nu_pos,g,h⟩,F.symm_apply_eq.mpr v.symm⟩

/-- A passage specified directly in arclength gives a small shooting arc
with exactly the stated boundary conditions. -/
theorem display_arcs {r : ℝ} (p : 0 < r) :
    ∃ η > 0, ∀ {Z s t}, law 0 Z → inside η Z → Passage Z s t →
      ∃ f, Phase.arc profile r f ∧
        Shooting.conditions P f = (0,0,0,opening Z s t) ∧ decode 1 0 (f 0).1 = Z s := by
  obtain ⟨η,pη,u⟩ := prepare p
  refine ⟨η,pη,?_⟩
  intro Z s t l v k
  have z := k.move
  obtain ⟨b,a,j⟩ := u 0 (translated Z s) (l.shift s) (fun x => v (s+x))
  obtain ⟨C,m⟩ := b.based z.positive z.start.1
  have y := C.shape
  rw [m] at y
  have w : t-s = C.S P := z.endpoint y.1 y.2.2.2.2 y.2.2.2.1
  have c : C.fits r := fun i _ _ => encode_small i a (j _).1 (j _).2
  have h : Passage (translated Z s) (C.S 0) (C.S P) := by rw [m,←w];exact z
  refine ⟨C.piece Frame.base,C.fits_arc c _,?_,?_⟩
  · rw [C.displayed h rfl,opening,m,←w,l.translate_open]
    simp [accumulated]
  · have e := C.readback Frame.base 0
    change decode Frame.base.sign 0 (C.state Frame.base 0) = Z s
    rw [e,Clock.point]
    simp [Frame.base,m,translated]

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

open Bernoulli
namespace Physical

def classified (η : ℝ) : Prop :=
  (∀ ⦃a Z⦄, law a Z → inside η Z → a = 0 ∧ ∃ s t, Passage Z s t) ∧
  (∀ ⦃Z Y s t u v⦄, law 0 Z → inside η Z → Passage Z s t →
     law 0 Y → inside η Y → Passage Y u v → opening Z s t = opening Y u v →
     (∀ x, Z (s+x) = Y (u+x)) ∧ t-s = v-u)

/-- All complete trajectories confined near the Bernoulli orbit have zero
pitch. Among them one real half-turn parameter determines the actual support
profile up to arclength origin. -/
theorem rigidity : ∃ η > 0, classified η := by
  obtain ⟨r,p,f⟩ := (Shooting.coordinate profile).1
  obtain ⟨δ,d,h⟩ := display_arcs p
  obtain ⟨ε,e,k⟩ := confinement one_pos
  refine ⟨min δ ε,lt_min d e,?_,?_⟩
  · intro a Z z w
    obtain ⟨m,b,C,_,u⟩ := k z (fun x => (lt_min_iff.mp (w x)).2)
    exact ⟨m,_,_,C.passage u⟩
  · intro Z Y s t u v z i k₁ y j k₂ a
    obtain ⟨F,pF,hF,dF⟩ := h z (fun x => (lt_min_iff.mp (i x)).1) k₁
    obtain ⟨G,pG,hG,dG⟩ := h y (fun x => (lt_min_iff.mp (j x)).1) k₂
    have b := f pF pG (by rw [hF,hG,a])
    have c : Z s = Y u := by rw [←dF,←dG,b (left_mem_Icc.mpr pos.le)]
    have l : translated Z s = translated Y u :=
      (z.shift s).unique (y.shift u) (s:=0) (by simpa [translated] using c)
    have m := k₂.move
    rw [←l] at m
    exact ⟨congrFun l,k₁.move.endpoint m.ordered m.interior m.finish.1⟩

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
variable {Z : ℝ → Point} {s t : ℝ}

def span (s t : ℝ) := 2*(t-s)

theorem Passage.span_pos (k : Passage Z s t) : 0 < span s t :=
  mul_pos two_pos (sub_pos.mpr k.ordered)

theorem Passage.period (k : Passage Z s t) (z : law 0 Z) : Function.Periodic Z (span s t) :=
  z.double k.start k.finish

/-- Velocity of curvature changes sign across the second reflection. -/
theorem Passage.rising (k : Passage Z s t) (z : law 0 Z) {x : ℝ}
    (h : x ∈ Ioo t (s + span s t)) : 0 < (Z x).2.1 := by
  have v := h.2
  unfold span at v
  have b := k.interior (2*t-x) ⟨by linarith,by linarith [h.1]⟩
  rw [z.reflected k.finish] at b
  exact neg_lt_zero.mp b

theorem Passage.no_early (k : Passage Z s t) (z : law 0 Z) {x : ℝ}
    (h : x ∈ Ioo 0 (span s t)) : Z (s+x) ≠ Z s := by
  intro c
  rcases lt_trichotomy (s+x) t with a|a|a
  · have b := k.interior (s+x) ⟨by linarith [h.1],a⟩
    rw [c,k.start.1] at b
    exact lt_irrefl _ b
  · rw [a] at c
    have b := k.negative
    rw [c] at b
    exact b.not_ge k.positive.le
  · have b := k.rising z (x:=s+x) ⟨a,by linarith [h.2]⟩
    rw [c,k.start.1] at b
    exact lt_irrefl _ b

theorem law.turn_add (z : law 0 Z) (L : ℝ) (p : Function.Periodic Z L) (x y : ℝ) :
    opening Z x (x+L) = opening Z y (y+L) := by
  have d (t : ℝ) : HasDerivAt (fun u => opening Z u (u+L)) 0 t := by
    apply (((z.accumulated_deriv (t+L)).comp_add_const t L).sub
      (z.accumulated_deriv t)).congr_deriv
    rw [p t,sub_self]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=x) (b:=y) (fun t _ => d t) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at e
  exact (sub_eq_zero.mp e.symm).symm

theorem Passage.doubled (k : Passage Z s t) (z : law 0 Z) (x : ℝ) :
    opening Z x (x + span s t) = 2*opening Z s t := by
  rw [z.turn_add _ (k.period z) x s]
  have d (y : ℝ) :
      HasDerivAt (fun u => accumulated Z (2*t-u) + accumulated Z u) 0 y := by
    apply (((z.accumulated_deriv (2*t-y)).comp y ((hasDerivAt_id' y).const_sub (2*t))).add
      (z.accumulated_deriv y)).congr_deriv
    rw [z.reflected k.finish]
    simp [reflectState]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=s) (b:=t) (fun u _ => d u) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero,show 2*t-t=t by ring] at e
  unfold opening span
  rw [show s+2*(t-s)=2*t-s by ring]
  linarith

end Physical

end ClosedSimilarity.HillReturn

namespace ClosedSimilarity.HillReturn

namespace Physical
variable {Z : ℝ → Point} {s t L : ℝ}

theorem period_nat (f : Function.Periodic Z L) (n : ℕ) :
    Function.Periodic Z ((n:ℝ)*L) := by simpa only [nsmul_eq_mul] using f.nsmul n

theorem Passage.returns (k : Passage Z s t) (z : law 0 Z) (l : 0 ≤ L) :
    Z (s+L) = Z s ↔ ∃ n : ℕ, L = n * span s t := by
  constructor
  · intro u
    let n := ⌊L/span s t⌋₊
    have a : (n:ℝ)*span s t ≤ L :=
      (le_div_iff₀ k.span_pos).mp (Nat.floor_le (div_nonneg l k.span_pos.le))
    have b : L < (n+1:ℝ)*span s t :=
      (div_lt_iff₀ k.span_pos).mp (Nat.lt_floor_add_one _)
    refine ⟨n,?_⟩
    by_contra h
    have c := k.no_early z (x:= L-n*span s t) ⟨sub_pos.mpr (lt_of_le_of_ne a (Ne.symm h)),by linarith⟩
    have d := period_nat (k.period z) n (s+(L-n*span s t))
    rw [show s+(L-n*span s t)+n*span s t=s+L by ring,u] at d
    exact c d.symm
  · rintro ⟨n,rfl⟩
    exact period_nat (k.period z) n s

theorem Passage.multiple_turn (k : Passage Z s t) (z : law 0 Z) (x : ℝ) (n : ℕ) :
    opening Z x (x + n*span s t) = n*(2*opening Z s t) := by
  induction n with
  | zero => simp [opening]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    have e := k.doubled z (x+n*span s t)
    unfold opening at *
    linarith

theorem Passage.minimal (k : Passage Z s t) (z : law 0 Z) (l : 0 < L)
    (p : Function.Periodic Z L) : span s t ≤ L := by
  exact le_of_not_gt fun h => k.no_early z ⟨l,h⟩ (p s)

end Physical

end ClosedSimilarity.HillReturn

#print axioms ClosedSimilarity.HillReturn.Physical.law.unique
#print axioms ClosedSimilarity.HillReturn.Physical.law.double
#print axioms ClosedSimilarity.HillReturn.Physical.confinement
#print axioms ClosedSimilarity.HillReturn.Physical.Clock.passage
#print axioms ClosedSimilarity.HillReturn.Physical.display_arcs
#print axioms ClosedSimilarity.HillReturn.Physical.rigidity
#print axioms ClosedSimilarity.HillReturn.Physical.Passage.doubled
#print axioms ClosedSimilarity.HillReturn.Physical.Passage.no_early
#print axioms ClosedSimilarity.HillReturn.Physical.Passage.returns
#print axioms ClosedSimilarity.HillReturn.Physical.Passage.multiple_turn
