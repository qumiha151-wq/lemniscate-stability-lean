module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Matching the two ends at a zero of curvature.
The certificate gives order and corner signs. For the existence argument
extend both continuous functions off the rectangle by clamping coordinates. -/
public noncomputable section
open Set
namespace FiveQuestions.SwitchMatch

abbrev Reading := ℝ × ℝ → ℝ

structure Ordered (A H : Reading) (I B : Set ℝ) : Prop where
  ax : ∀ b ∈ B, StrictMonoOn (fun x => A (x,b)) I
  ab : ∀ x ∈ I, StrictMonoOn (fun b => A (x,b)) B
  hx : ∀ b ∈ B, StrictAntiOn (fun x => H (x,b)) I
  hb : ∀ x ∈ I, StrictMonoOn (fun b => H (x,b)) B

variable {A H : Reading} {I B : Set ℝ}

theorem no_order {x y b c : ℝ} (o : Ordered A H I B)
    (hx : x ∈ I) (hy : y ∈ I) (hb : b ∈ B) (hc : c ∈ B)
    (ha : A (x,b) = A (y,c)) (hh : H (x,b) = H (y,c)) :
    ¬ b < c := by
  intro h
  rcases le_total x y with hxy|hyx
  · exact (lt_irrefl _ ((o.ax b hb).monotoneOn hx hy hxy |>.trans_lt
      ((o.ab y hy) hb hc h) |>.trans_eq ha.symm))
  · exact (lt_irrefl _ ((o.hx b hb).antitoneOn hy hx hyx |>.trans_lt
      ((o.hb y hy) hb hc h) |>.trans_eq hh.symm))

theorem joint_injection (o : Ordered A H I B) :
    InjOn (fun z => (A z,H z)) (I ×ˢ B) := by
  rintro ⟨x,b⟩ ⟨hx,hb⟩ ⟨y,c⟩ ⟨hy,hc⟩ h
  have ha : A (x,b) = A (y,c) := congrArg Prod.fst h
  have hh : H (x,b) = H (y,c) := congrArg Prod.snd h
  have e : b = c := le_antisymm
    (le_of_not_gt (no_order o hy hx hc hb ha.symm hh.symm))
    (le_of_not_gt (no_order o hx hy hb hc ha hh))
  subst c
  exact Prod.ext ((o.ax b hb).injOn hx hy ha) rfl

theorem corners {l r p q : ℝ} (hlr : l ≤ r) (hpq : p ≤ q)
    (o : Ordered A H (Icc l r) (Icc p q)) (hA : Continuous A) (hH : Continuous H)
    (al : A (l,q) ≤ 0) (ar : 0 ≤ A (r,p))
    (hl : H (l,p) ≤ 0) (hr : 0 ≤ H (r,q)) :
    ∃! z, z ∈ Icc l r ×ˢ Icc p q ∧ A z = 0 ∧ H z = 0 := by
  have pl := left_mem_Icc.mpr hpq
  have qr := right_mem_Icc.mpr hpq
  have ll := left_mem_Icc.mpr hlr
  have rr := right_mem_Icc.mpr hlr
  have root : ∀ b ∈ Icc p q, ∃ x ∈ Icc l r, A (x,b) = 0 := by
    intro b hb
    have ha : Continuous (fun x => A (x,b)) :=
      hA.comp (continuous_id.prodMk continuous_const)
    exact intermediate_value_Icc hlr ha.continuousOn
      ⟨((o.ab l ll).monotoneOn hb qr hb.2).trans al,
       ar.trans ((o.ab r rr).monotoneOn pl hb hb.1)⟩
  let S := (Icc l r ×ˢ Icc p q) ∩ {z | A z = 0}
  have hs : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq hA continuous_const)
  let M := Prod.snd '' (S ∩ {z | H z ≤ 0})
  let P := Prod.snd '' (S ∩ {z | 0 ≤ H z})
  have hm : IsClosed M :=
    ((hs.inter_right (isClosed_le hH continuous_const)).image continuous_snd).isClosed
  have ht : IsClosed P :=
    ((hs.inter_right (isClosed_le continuous_const hH)).image continuous_snd).isClosed
  have cover : Icc p q ⊆ M ∪ P := by
    intro b hb
    obtain ⟨x,hx,h⟩ := root b hb
    rcases le_total (H (x,b)) 0 with hh|hh
    · exact Or.inl ⟨(x,b),⟨⟨⟨hx,hb⟩,h⟩,hh⟩,rfl⟩
    · exact Or.inr ⟨(x,b),⟨⟨⟨hx,hb⟩,h⟩,hh⟩,rfl⟩
  obtain ⟨x,hx,ax⟩ := root p pl
  obtain ⟨y,hy,ay⟩ := root q qr
  have lp : H (x,p) ≤ 0 := ((o.hx p pl).antitoneOn ll hx hx.1).trans hl
  have hq : 0 ≤ H (y,q) := hr.trans ((o.hx q qr).antitoneOn hy rr hy.2)
  have cm : (Icc p q ∩ M).Nonempty :=
    ⟨p,pl,(x,p),⟨⟨⟨hx,pl⟩,ax⟩,lp⟩,rfl⟩
  have cp : (Icc p q ∩ P).Nonempty :=
    ⟨q,qr,(y,q),⟨⟨⟨hy,qr⟩,ay⟩,hq⟩,rfl⟩
  obtain ⟨b,hb,⟨⟨u,c⟩,⟨⟨⟨hu,_⟩,au⟩,gu⟩,hc⟩,⟨⟨w,d⟩,⟨⟨⟨hw,_⟩,aw⟩,gw⟩,hd⟩⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc M P hm ht cover cm cp
  change c = b at hc
  change d = b at hd
  subst c d
  have eu : u = w := (o.ax b hb).injOn hu hw (au.trans aw.symm)
  subst w
  have gh : H (u,b) = 0 := le_antisymm gu gw
  refine ⟨(u,b),⟨⟨hu,hb⟩,au,gh⟩,?_⟩
  rintro z ⟨hz,hza,hzg⟩
  exact joint_injection o hz ⟨hu,hb⟩ (Prod.ext (hza.trans au.symm) (hzg.trans gh.symm))

/-- Two shots read the same slope. The other two coordinates reverse. -/
theorem central {V F G : ℝ → ℝ} {x y : ℝ} (h : InjOn V I)
    (hx : x ∈ I) (hy : y ∈ I) (hv : V x = V y)
    (hf : F x = -F y) (hg : G x = -G y) :
    x = y ∧ F x = 0 ∧ G x = 0 := by
  have e := h hx hy hv
  subst y
  exact ⟨rfl,by linarith only [hf],by linarith only [hg]⟩

theorem separator {r f g : ℝ} :
    (g-r*f < 0 → 0 < -g-r*(-f)) ∧ (0 < g-r*f → -g-r*(-f) < 0) := by
  constructor <;> intro h <;> linarith

/-- Bounds on the slope defect that locate a possible pair of one-switch shots. -/
def One (t u f : ℝ) :=
  (u ≤ -(1/32) → f < 0) ∧ (1/32 ≤ u → 0 < f) ∧
  (-(1/32) ≤ u → u ≤ 1/32 → t ∈ Icc (45/8 : ℝ) (50/8))

theorem one_pair {x y u f : ℝ} (h : One x u f) (j : One y u (-f)) :
    -(1/32) < u ∧ u < 1/32 ∧
    x ∈ Icc (45/8 : ℝ) (50/8) ∧ y ∈ Icc (45/8 : ℝ) (50/8) := by
  have l : -(1/32) < u := lt_of_not_ge fun a => by linarith only [h.1 a,j.1 a]
  have r : u < 1/32 := lt_of_not_ge fun a => by linarith only [h.2.1 a,j.2.1 a]
  exact ⟨l,r,h.2.2 l.le r.le,j.2.2 l.le r.le⟩

def signed (p f g : ℝ) := f - (113/100 + (37/100)*(p-19/8))*g

def Bracket (l r v f : ℝ) := (v ≤ l → f < 0) ∧ (r ≤ v → 0 < f)

theorem bracket {l r v f : ℝ} (h : Bracket l r v f) (j : Bracket l r v (-f)) :
    l < v ∧ v < r := by
  constructor
  · exact lt_of_not_ge fun a => by linarith only [h.1 a,j.1 a]
  · exact lt_of_not_ge fun a => by linarith only [h.2 a,j.2 a]

/-- The sequence of separator tests before the small pitch rectangle.
The program checks the implication on every candidate middle zero. -/
def Three (b v f g x t : ℝ) :=
  -(5/16) < f ∧ (v ≤ 29/16 → g+f/2 < 0) ∧
  (29/16 ≤ v → f ≤ 5/16 → g < 9/20 ∧
   (-(9/20) ≤ g →
     Bracket (3/32) (9/64) b (signed v f g) ∧
     (3/32 < b → b < 9/64 →
       Bracket (9/4) (5/2) v f ∧
       (9/4 ≤ v → v ≤ 5/2 →
         Bracket (29/256) (30/256) b (signed v f g) ∧
         (29/256 ≤ b → b ≤ 30/256 →
           Bracket (75/32) (77/32) v f ∧
           (75/32 ≤ v → v ≤ 77/32 →
             x ∈ Icc (13/4 : ℝ) (7/2) ∧ t ∈ Icc (16 : ℝ) (65/4)))))))

theorem three_pair {b v f g x t y u : ℝ} (a : Three b v f g x t)
    (d : Three b v (-f) (-g) y u) :
    b ∈ Ioo (29/256 : ℝ) (30/256) ∧ v ∈ Ioo (75/32 : ℝ) (77/32) ∧
    x ∈ Icc (13/4 : ℝ) (7/2) ∧ t ∈ Icc (16 : ℝ) (65/4) := by
  have v0 : 29/16 < v := lt_of_not_ge fun w => by
    linarith only [a.2.1 w,d.2.1 w]
  obtain ⟨g₁,a₁⟩ := a.2.2 v0.le (by linarith only [d.1])
  obtain ⟨g₂,d₁⟩ := d.2.2 v0.le (by linarith only [a.1])
  obtain ⟨a₂,h⟩ := a₁ (by linarith only [g₂])
  obtain ⟨d₂,j⟩ := d₁ (by linarith only [g₁])
  have e : signed v (-f) (-g) = -signed v f g := by unfold signed; ring
  rw [e] at d₂
  obtain ⟨l,r⟩ := bracket a₂ d₂
  obtain ⟨a₃,h'⟩ := h l r
  obtain ⟨d₃,j'⟩ := j l r
  obtain ⟨vl,vr⟩ := bracket a₃ d₃
  obtain ⟨a₄,h''⟩ := h' vl.le vr.le
  obtain ⟨d₄,j''⟩ := j' vl.le vr.le
  rw [e] at d₄
  obtain ⟨bl,br⟩ := bracket a₄ d₄
  obtain ⟨a₅,h₅⟩ := h'' bl.le br.le
  obtain ⟨d₅,_⟩ := j'' bl.le br.le
  obtain ⟨w,z⟩ := bracket a₅ d₅
  exact ⟨⟨bl,br⟩,⟨w,z⟩,h₅ w.le z.le⟩

theorem paired_motion {a b : ℝ} (h : 0 < a → a < 116/1000)
    (j : b < -(279/1000)) : a+b < -(163/1000) := by
  rcases le_or_gt a 0 with k|k
  · linarith only [k,j]
  · linarith only [j,h k]

theorem nonsingular {x y p q v : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : p < 0) (hq : 0 < q) (hv : v ≠ 0) :
    v*(x*q-y*p) ≠ 0 := by
  exact mul_ne_zero hv (sub_pos.mpr ((mul_neg_of_pos_of_neg hy hp).trans
    (mul_pos hx hq))).ne'

/-- If the leading transition has speed in the certified window,
the reverse direction cannot have the same number of crossings.
With six crossings the only alternative would use a five-switch shot. -/
theorem exclusion {i j : ℕ} {b : ℝ}
    (hi : i = 3 ∨ i = 5 ∨ 7 ≤ i) (hj : j = 1 ∨ j = 3 ∨ 5 ≤ j)
    (g3 : i = 3 → b ∈ Icc (7/64 : ℝ) (1/8))
    (s1 : j = 1 → b ∈ Icc (2404707666/2^33 - 1/2^24 : ℝ)
      (2404707666/2^33 + 1/2^24))
    (s3 : b ∈ Icc (7/64 : ℝ) (1/8) → j ≠ 3)
    (g5 : b ∈ Icc (2404707666/2^33 - 1/2^24 : ℝ)
      (2404707666/2^33 + 1/2^24) → i ≠ 5) : 8 ≤ i+j := by
  rcases hi with h|h|h
  · rcases hj with k|k|k
    · linarith only [(g3 h).2,(s1 k).1]
    · exact False.elim (s3 (g3 h) k)
    · omega
  · rcases hj with k|k|k
    · exact False.elim (g5 (s1 k) h)
    · omega
    · omega
  · omega

theorem at_most_six {r m n : ℕ} (h : 2*r+8*m ≤ n) (hn : n ≤ 6) :
    m = 0 ∧ r ≤ 3 := by omega

/-- M is the combined mass of the two opposite directions, W the
mass of profiles with three strict switches. -/
theorem four_zeros {M W c w rate : ℝ} (hm : 2 ≤ M) (hw : 0 ≤ W)
    (hz : M + 2*W ≤ 4) (hc : 279/1000 ≤ c) (ho : w ≤ 116/1000)
    (hr : rate ≤ 4*(w*W-c*(M-W))) : rate ≤ -(163/250) := by
  have h : 0 ≤ M-W := by linarith only [hm,hz]
  linarith only [hm,hz,hr,mul_le_mul_of_nonneg_right ho hw,
    mul_le_mul_of_nonneg_right hc h]

#print axioms no_order
#print axioms joint_injection
#print axioms corners
#print axioms central
#print axioms separator
#print axioms one_pair
#print axioms bracket
#print axioms three_pair
#print axioms paired_motion
#print axioms nonsingular
#print axioms exclusion
#print axioms at_most_six
#print axioms four_zeros
end FiveQuestions.SwitchMatch
