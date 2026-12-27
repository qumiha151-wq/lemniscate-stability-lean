import PhaseHullFlow.LogProduction

/-! # Strict comparison on a compact phase interval -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

theorem entropy_top (i : Law P a b M β c G D N X U V W)
    (p : 0<ε) (h : ε≤d) (A : ∀ t∈G,∀ x∈uIcc 0 P,X t x≤k)
    (j : s∈G) (l : t∈G) :
    entropy P k ε X t-entropy P k ε X s ≤ P*(Real.log (k+d+M)-Real.log ε) := by
  have H := i.pos
  have u (t) (j : t∈G) := (log_ac p (i.toStrip.xac j) (A t j)).continuousOn.intervalIntegrable
    (μ:=volume)
  unfold entropy over
  rw [←intervalIntegral.integral_sub (u _ l) (u _ j)]
  refine le_trans (b:=∫ _ in (0:ℝ)..P,Real.log (k+d+M)-Real.log ε) ?_
    (by rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero])
  apply intervalIntegral.integral_mono_on H.le ((u _ l).sub (u _ j)) intervalIntegrable_const
  intro x z
  have y : x∈uIcc 0 P := by rwa [uIcc_of_le H.le]
  have a := Real.log_le_log p (room_ge (A _ l x y))
  have b := Real.log_le_log (room_pos p (A _ j x y))
    (show room k ε (X s x)≤k+d+M by unfold room;linarith only [h,(abs_le.mp (i.bounded s j x z)).1])
  unfold costLog
  linarith only [a,b]

theorem quadratic_conflict (h : 0<a) (p : 0<P) (b : ℝ) :
    ∃ R : ℝ,0<R ∧ P*R+b<a*R^2 := by
  let R := 1+(P+|b|)/a
  have y : 1≤R := le_add_of_nonneg_right (by positivity)
  have w : a*R=P+|b|+a := by unfold R;field_simp;ring
  have q := le_mul_of_one_le_right (abs_nonneg b) y
  have n := mul_pos h (zero_lt_one.trans_le y)
  exact ⟨R,zero_lt_one.trans_le y,by
    nlinarith only [congrArg (fun x => x*R) w,q,n,le_abs_self b]⟩

end

/-! ## Excluding a persistent supporting line by logarithmic production -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem no_plateau (h : 0<d) (A : ∀ t∈G,∀ x∈uIcc 0 P,X t x≤k)
    (B : ∀ t∈G,∃ y∈Icc 0 P,X t y=k) (C : ∀ t∈G,∃ x∈Icc 0 P,X t x≤k-d)
    (j : s∈G) (l : t∈G) (r : s<t) : False := by
  have H := i.pos
  have m := i.constant
  have z := i.lower
  let α := β/2*c^2/P
  have a : 0<α := by unfold α;positivity
  obtain ⟨R,L,E⟩ := quadratic_conflict (mul_pos (sub_pos.mpr r) a) H
    (P*(Real.log (k+d+M)-Real.log d)+β/2*M*(N t-N s))
  let δ := d / Real.exp R
  have p : 0<δ := by unfold δ;positivity
  have v : δ≤d := div_le_self h.le (Real.one_le_exp L.le)
  have f : Real.log d-Real.log δ=R := by
    rw [show δ=d/Real.exp R from rfl,Real.log_div h.ne' (Real.exp_pos _).ne',Real.log_exp];ring
  have w (u) (y : u∈G) :
      α*R^2-β/2*M*D u≤pair P (fun x => probe k δ (X u x)) (V u) := by
    obtain ⟨x,e,g⟩ := C u y
    obtain ⟨q,o,b₁⟩ := B u y
    have J := log_square H p (A u y) (i.toStrip.xac y) (i.ac u y)
      (i.slope u y) e o b₁ g (by rw [f];exact L.le) h
    rw [f] at J
    have k₁ := mul_le_mul_of_nonneg_left J a.le
    have F : α*P=β/2*c^2 := div_mul_cancel₀ _ H.ne'
    apply le_trans _ (i.production p y (A u y))
    rw [←mul_assoc,F] at k₁
    linarith only [k₁]
  have J := (log_day i p A).budget i.clock w j l r.le
  have K := J.trans (entropy_top i p v A j l)
  linarith only [K,E,congrArg (fun x => P*x) f]
end Law

end

/-! ## Restricting the weak time data without changing the regular slices -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

def betweenClock (D : ℝ → ℝ) (s x : ℝ) := ∫ u in s..x, D u

theorem subinterval (j : s∈G) (l : t∈G) (r : s<t) :
    Law P s t M β c (G∩Ioo s t) D (betweenClock D s) X U V W := by
  have y := i.clock
  have q := y.good j
  have v := y.good l
  have A := Ioo_subset_Icc_self q
  have B := Ioo_subset_Icc_self v
  have I := Icc_subset_Icc q.1.le v.2.le
  have J : Clock s t (G∩Ioo s t) D (betweenClock D s) := by
    refine ⟨r,inter_subset_right,?_,y.pos,y.interval A B,rfl⟩
    filter_upwards [y.full] with x g h
    exact ⟨g (Ioo_subset_Ioo q.1.le v.2.le h),h⟩
  have K : Time.Path P s t (G∩Ioo s t) (betweenClock D s) X V := by
    refine ⟨fun x h => i.path.spatial x (I h),fun x h => i.path.loop x h.1,?_,
      fun x h => i.path.speed x h.1,fun x h => i.path.weak x h.1⟩
    intro x h z w
    rw [J.inc _ h _ w,←y.inc x (I h) z (I w)]
    exact i.path.move x (I h) z (I w)
  exact ⟨⟨i.pos,i.cap,J,K,fun x h => i.slope _ h.1,fun x h => i.ac _ h.1,
    fun x h => i.loop _ h.1,fun x h => i.control _ h.1,fun x h => i.size _ h.1⟩,
    i.constant,i.lower,fun x h => i.bounded _ h.1,fun x h => i.active _ h.1,
    fun x h => i.speed _ h.1,fun x h => i.elliptic _ h.1,fun x h => i.coefficient _ h.1,
    fun x h => i.equation _ h.1⟩

end Law

end

/-! ## Both signs of a projection and nonconstant regular slices -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem nonflat (j : s∈G) (e : ∀ x∈Icc 0 P,X s x≤k) : ∃ y∈Icc 0 P,X s y<k := by
  by_contra! h
  have z : U s =ᵐ[volume.restrict (Icc 0 P)] 0 := by
    rw [←restrict_Ioo_eq_restrict_Icc]
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [i.slope s j] with x g a
    have v : HasDerivAt (X s) 0 x := by
      apply (hasDerivAt_const x k).congr_of_eventuallyEq
      filter_upwards [Icc_mem_nhds a.1 a.2] with y b
      exact (e _ b).antisymm (h _ b)
    rw [←g (by rw [uIoc_of_le i.pos.le];exact Ioo_subset_Ioc_self a),v.deriv]
    rfl
  obtain ⟨x,b,w⟩ := i.active s j
  have y := (i.ac s j).continuousOn
  rw [uIcc_of_le i.pos.le] at y
  exact w (Measure.eqOn_Icc_of_ae_eq volume i.pos.ne z y continuousOn_const b)

theorem opposite :
    Law P a b M β c G D N (fun t x => -X t x) (fun t x => -U t x)
      (fun t x => -V t x) W := by
  have q (f) (l : Sq P f) : Sq P (fun x => -f x) := by simpa using sq_mul (-1) l
  have H : Time.Path P a b G N (fun t x => -X t x) (fun t x => -V t x) := by
    refine ⟨fun t h => (i.path.spatial _ h).fun_neg,
      fun t h => congrArg Neg.neg (i.path.loop _ h),?_,fun t h => q _ (i.path.speed t h),?_⟩
    · intro s j t l
      have m : (fun x => -X t x- -X s x)=(fun x => -(X t x-X s x)) := by ext;ring
      rw [m];simpa only [normSq,neg_sq] using i.path.move _ j _ l
    intro s j f g
    simpa only [pair,mul_neg,intervalIntegral.integral_neg] using (i.path.weak _ j f g).fun_neg
  refine ⟨⟨i.pos,i.cap,i.clock,H,?_,fun t h => (i.ac _ h).fun_neg,
    fun t h => congrArg Neg.neg (i.loop _ h),?_,?_⟩,i.constant,i.lower,?_,?_,?_,
    i.elliptic,i.coefficient,?_⟩
  · intro s j
    filter_upwards [i.slope _ j] with x g l
    rw [deriv.fun_neg,g l]
  · intro s j
    have h : deriv (fun x => -U s x)=(fun x => -deriv (U s) x) := by ext;rw [deriv.fun_neg]
    rw [h]
    exact ⟨q _ (i.control s j).1,by simpa only [normSq,neg_sq] using (i.control s j).2⟩
  · intro s j;simpa only [normSq,neg_sq] using i.size _ j
  · intro s j x l;simpa only [abs_neg] using i.bounded _ j _ l
  · intro s j;simpa only [ne_eq,neg_eq_zero] using i.active _ j
  · intro s j;simpa only [normSq,neg_sq] using i.speed _ j
  intro s j
  filter_upwards [i.equation s j] with x g l
  rw [deriv.fun_neg,g l];ring
end Law

end

/-! ## Strict increase of each scalar support value -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}

namespace Law
variable (i : Law P a b M β c G D N X U V W)
include i

theorem strict (j : s∈G) (l : t∈G) (r : s<t)
    (e : ∀ x∈Icc 0 P,X t x≤k) : ∀ x∈Icc 0 P,X s x<k := by
  have H := i.weak j l r.le e
  obtain ⟨y,o,w⟩ := i.nonflat j H
  intro x z
  by_contra! E
  let G' := G∩Ioo s t
  have I := i.subinterval j l r
  have A (u) (g : u∈G') : ∀ x∈uIcc 0 P,X u x≤k := by
    rw [uIcc_of_le i.pos.le]
    exact i.weak g.1 l g.2.2.le e
  have B (u) (g : u∈G') : ∃ y∈Icc 0 P,X u y=k := by
    have W := (i.toStrip.xac g.1).continuousOn
    rw [uIcc_of_le i.pos.le] at W
    obtain ⟨v,m,n⟩ := isCompact_Icc.exists_isMaxOn ⟨x,z⟩ W
    have b := i.weak j g.1 g.2.1.le (k:=X u v) (fun _ s => n s)
    exact ⟨v,m,(i.weak g.1 l g.2.2.le e _ m).antisymm (E.trans (b x z))⟩
  have C (u) (g : u∈G') : ∃ v∈Icc 0 P,X u v≤k-(k-X s y) := by
    have W := (i.toStrip.xac g.1).continuousOn
    rw [uIcc_of_le i.pos.le] at W
    obtain ⟨v,m,n⟩ := isCompact_Icc.exists_isMinOn ⟨x,z⟩ W
    have b := i.opposite.weak j g.1 g.2.1.le (k:= -X u v) (fun _ h => neg_le_neg (n h))
    exact ⟨v,m,by rw [sub_sub_cancel];exact neg_le_neg_iff.mp (b y o)⟩
  obtain ⟨u,h₀,h₁⟩ := exists_between r
  obtain ⟨v,h₂,h₃⟩ := exists_between h₀
  obtain ⟨q,h₄,h₅⟩ := exists_between h₁
  obtain ⟨b,h₆,h₇⟩ := exists_between h₅
  obtain ⟨y₁,a₁,b₁,_⟩ := I.clock.pick ⟨h₂,h₃.trans h₁⟩ ⟨h₀,h₁⟩ h₃
  obtain ⟨y₂,a₂,b₂,_⟩ := I.clock.pick ⟨h₀.trans h₄,h₅⟩ ⟨(h₀.trans h₄).trans h₆,h₇⟩ h₆
  exact I.no_plateau (sub_pos.mpr w) A B C a₁ a₂ ((b₁.2.trans_lt h₄).trans_le b₂.1)
end Law

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.entropy_top
#print axioms MigrationGeometry.PhaseHulls.quadratic_conflict
#print axioms MigrationGeometry.PhaseHulls.Law.no_plateau
#print axioms MigrationGeometry.PhaseHulls.Law.subinterval
#print axioms MigrationGeometry.PhaseHulls.Law.nonflat
#print axioms MigrationGeometry.PhaseHulls.Law.opposite
#print axioms MigrationGeometry.PhaseHulls.Law.strict
