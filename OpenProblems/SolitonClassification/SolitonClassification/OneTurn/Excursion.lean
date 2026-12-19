import SolitonClassification.Minimum.Physical

/-! # Negative excursions and their integrals -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


/-- Always normalized by the *full* period, even on a subinterval. -/
def J (a b : ℝ) (f : ℝ → ℝ) := (∫ t in a..b,f t)/tau

def dip (k : ℝ → ℝ) (s : ℝ) := max (-k s) 0
def hill (k : ℝ → ℝ) (s : ℝ) := max (k s) 0

variable {f g k : ℝ → ℝ} {a b c l r : ℝ}

theorem dip_c (ck : Continuous k) : Continuous (dip k) := ck.neg.max continuous_const
theorem hill_c (ck : Continuous k) : Continuous (hill k) := ck.max continuous_const
theorem dip_nn (k : ℝ → ℝ) (s : ℝ) : 0 ≤ dip k s := le_max_right _ _
theorem hill_nn (k : ℝ → ℝ) (s : ℝ) : 0 ≤ hill k s := le_max_right _ _
theorem dip_p (pk : Function.Periodic k tau) : Function.Periodic (dip k) tau :=
  pk.comp (fun x => max (-x) 0)
theorem hill_p (pk : Function.Periodic k tau) : Function.Periodic (hill k) tau :=
  pk.comp (fun x => max x 0)
theorem dip_eq (h : k a ≤ 0) : dip k a = -k a := max_eq_left (neg_nonneg.mpr h)
theorem dip_zero (h : 0 ≤ k a) : dip k a = 0 := max_eq_right (neg_nonpos.mpr h)
theorem hill_eq (h : 0 ≤ k a) : hill k a = k a := max_eq_left h
theorem hill_zero (h : k a ≤ 0) : hill k a = 0 := max_eq_right h

theorem J_eq (h : a ≤ b) (i : ∀ s ∈ Icc a b, f s = g s) : J a b f = J a b g := by
  unfold J
  exact congrArg (· / tau) (intervalIntegral.integral_congr (by rwa [uIcc_of_le h]))
theorem J_mul (x : ℝ) (f : ℝ → ℝ) : J a b (fun t => x*f t)=x*J a b f := by
  rw [J,J,intervalIntegral.integral_const_mul,mul_div_assoc]
theorem J_add (cf : Continuous f) (cg : Continuous g) :
    J a b (fun t => f t+g t)=J a b f+J a b g := by
  rw [J,J,J,intervalIntegral.integral_add (cf.intervalIntegrable ..) (cg.intervalIntegrable ..),
    add_div]
theorem J_sub (cf : Continuous f) (cg : Continuous g) :
    J a b (fun t => f t-g t)=J a b f-J a b g := by
  rw [J,J,J,intervalIntegral.integral_sub (cf.intervalIntegrable ..) (cg.intervalIntegrable ..),
    sub_div]
theorem J_join (cf : Continuous f) : J a b f + J b c f = J a c f := by
  rw [J,J,J,←add_div,intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable ..) (cf.intervalIntegrable ..)]
theorem J_c (x : ℝ) : J a b (fun _ => x)=(b-a)*x/tau := by
  rw [J,intervalIntegral.integral_const,smul_eq_mul]
theorem J_nn (h : a ≤ b) (i : ∀ s ∈ Icc a b, 0 ≤ f s) : 0 ≤ J a b f :=
  div_nonneg (intervalIntegral.integral_nonneg h i) tp.le
theorem J_le (h : a ≤ b) (cf : Continuous f) (cg : Continuous g)
    (i : ∀ s ∈ Icc a b, f s ≤ g s) : J a b f ≤ J a b g := by
  have p := J_nn (f:=fun t => g t-f t) h (fun t m => sub_nonneg.mpr (i t m))
  rwa [J_sub cg cf,sub_nonneg] at p
theorem J_period (a : ℝ) (pf : Function.Periodic f tau) :
    J a (a+tau) f = av f := by
  rw [J,pf.intervalIntegral_add_eq a 0,zero_add,av_def,mul_div_cancel_left₀ _ tp.ne']
theorem J_inside (i : l ≤ a) (j : b ≤ l+tau) (cf : Continuous f)
    (pf : Function.Periodic f tau) (nn : ∀ t, 0 ≤ f t) :
    J a b f ≤ av f := by
  rw [←J_period l pf,←J_join (a:=l) (b:=b) cf,←J_join (a:=l) (b:=a) cf]
  linarith only [J_nn i (fun t _ => nn t),J_nn j (fun t _ => nn t)]

theorem primitive_d (cf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun y => ∫ x in a..y,f x) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable ..)
    cf.stronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt

theorem primitive_c (cf : Continuous f) (a : ℝ) :
    Continuous (fun y => ∫ x in a..y,f x) := cont (primitive_d cf a)

theorem J_cs (h : a ≤ b) (cf : Continuous f) (cg : Continuous g) :
    J a b (fun s => f s*g s)^2 ≤ J a b (fun s => f s^2)*J a b (fun s => g s^2) := by
  let x := J a b (fun s => f s*g s)
  let y := J a b (fun s => f s^2)
  let z := J a b (fun s => g s^2)
  have aux (u v : ℝ) : 0 ≤ u^2*y+2*u*v*x+v^2*z := by
    have p := J_nn (f:=fun s => u^2*f s^2+2*u*v*(f s*g s)+v^2*g s^2) h
      (fun t _ => by nlinarith only [sq_nonneg (u*f t+v*g t)])
    rw [J_add (by fun_prop) (by fun_prop),J_add (by fun_prop) (by fun_prop),J_mul,J_mul,J_mul] at p
    exact p
  change x^2 ≤ y*z
  rcases (show 0 ≤ y from J_nn h (fun t _ => sq_nonneg (f t))).eq_or_lt with i|i
  · by_contra! e
    rw [←i,zero_mul] at e
    have w := aux (-(z+1)/(2*x)) 1
    rw [←i] at w
    have nx : x≠0 := by intro p; rw [p] at e;norm_num at e
    have r : 2*(-(z+1)/(2*x))*1*x= -(z+1) := by field_simp
    rw [r] at w
    linarith
  · apply le_of_mul_le_mul_left _ i
    linarith only [aux (-x) y]

/-- A closed interval where curvature is nonpositive, with two zero endpoints.
Interior zeros are allowed. -/
structure Lobe (k : ℝ → ℝ) (a b : ℝ) : Prop where
  ab : a ≤ b
  left : k a=0
  right : k b=0
  neg : ∀ t∈Icc a b,k t ≤ 0

/-- A local integral estimate on negative intervals implies the global one.
The maximum is taken on the closed complement, so accumulation of zeros
does not require enumeration or summation of the components. -/
theorem glue (ck : Continuous k) (cf : Continuous f) (lr : l ≤ r)
    (hl : 0 ≤ k l) (hr : 0 ≤ k r) (off : ∀ t, 0 ≤ k t → 0 ≤ f t)
    (each : ∀ a b, l ≤ a → b ≤ r → Lobe k a b → 0 ≤ J a b f) :
    0 ≤ J l r f := by
  suffices m : ∀ ε : ℝ, 0 < ε → 0 ≤ (∫ t in l..r, f t)+ε*(r-l) by
    apply div_nonneg _ tp.le
    rcases lr.eq_or_lt with e|e
    · rw [e];simp
    have p := m (-(∫ t in l..r, f t)/(2*(r-l)))
    by_contra! i
    specialize p (div_pos (by linarith only [i]) (by linarith only [e]))
    rw [show -(∫ t in l..r,f t)/(2*(r-l))*(r-l)= -(∫ t in l..r,f t)/2 by
      field_simp [(sub_pos.mpr e).ne']] at p
    linarith only [p,i]
  intro ε he
  let P (y : ℝ) := (∫ t in l..y,f t)+ε*(y-l)
  have cp : Continuous P := (primitive_c cf l).add (by fun_prop)
  have diff (x y : ℝ) : P y-P x=(∫ t in x..y,f t)+ε*(y-x) := by
    unfold P
    rw [←intervalIntegral.integral_add_adjacent_intervals
      (cf.intervalIntegrable l x) (cf.intervalIntegrable x y)]
    ring
  let K := {t | 0 ≤ k t}
  have closed : IsClosed K := isClosed_le continuous_const ck
  have h : (Icc l r ∩ K).Nonempty := ⟨l,⟨le_rfl,lr⟩,hl⟩
  obtain ⟨x,⟨⟨lx,xr⟩,hx⟩,mx⟩ := (isCompact_Icc.inter_right closed).exists_isMaxOn h cp.continuousOn
  rcases xr.eq_or_lt with i|i
  · have z : P l ≤ P x := mx (show l ∈ Icc l r ∩ K from ⟨⟨le_rfl,lr⟩,hl⟩)
    rw [i] at z
    simpa [P] using z
  have pos : -ε < f x := lt_of_lt_of_le (neg_neg_of_pos he) (off x hx)
  obtain ⟨w,xw,pp⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (inter_mem (Icc_mem_nhdsGT i) (mem_nhdsWithin_of_mem_nhds
      (cf.continuousAt.preimage_mem_nhds (Ioi_mem_nhds pos))))
  change x < w at xw
  have wr := (pp (right_mem_Ioc.mpr xw)).1.2
  have between (z : ℝ) (xz : x < z) (zw : z ≤ w) (hz : z∈K) : False := by
    have p := intervalIntegral.integral_pos (f:=fun t => f t+ε) xz
      (cf.add continuous_const).continuousOn
      (fun t ht => (neg_lt_iff_pos_add.mp (show -ε < f t from
        (pp ⟨ht.1,ht.2.trans zw⟩).2)).le) ⟨x,left_mem_Icc.mpr xz.le,by linarith only [pos]⟩
    rw [intervalIntegral.integral_add (cf.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),
      intervalIntegral.integral_const,smul_eq_mul] at p
    have t : P z ≤ P x := mx (show z∈Icc l r ∩ K from
      ⟨⟨lx.trans xz.le,zw.trans wr⟩,hz⟩)
    linarith only [diff x z,p,t]
  obtain ⟨y,⟨⟨wy,yr⟩,hy⟩,my⟩ := (isCompact_Icc.inter_right closed).exists_isMinOn
    (show (Icc w r ∩ K).Nonempty from ⟨r,⟨wr,le_rfl⟩,hr⟩) continuousOn_id
  have xy := xw.trans_le wy
  have nn : Icc x y ⊆ {t | k t ≤ 0} := by
    rw [←closure_Ioo xy.ne]
    apply closure_minimal _ (isClosed_le ck continuous_const)
    intro z hz
    by_contra hk
    have zK : z ∈ K := (not_le.mp (show ¬ k z ≤ 0 from hk)).le
    have wz := lt_of_not_ge fun p => between z hz.1 p zK
    exact hz.2.not_ge (my (show z∈Icc w r ∩ K from
      ⟨⟨wz.le,hz.2.le.trans yr⟩,zK⟩))
  have i₁ : k x = 0 := le_antisymm (nn (left_mem_Icc.mpr xy.le)) hx
  have i₂ : k y = 0 := le_antisymm (nn (right_mem_Icc.mpr xy.le)) hy
  have j := each x y lx yr ⟨xy.le,i₁,i₂,fun _ a => nn a⟩
  have jm := (le_div_iff₀ tp).mp j
  have mm : P y ≤ P x := mx (show y∈Icc l r ∩ K from ⟨⟨lx.trans xy.le,yr⟩,hy⟩)
  linarith only [diff x y,jm,mm,mul_pos he (sub_pos.mpr xy)]

theorem J_cont (cf : Continuous f) : Continuous (fun p : ℝ × ℝ => J p.1 p.2 f) := by
  have e : (fun p : ℝ × ℝ => J p.1 p.2 f) =
      fun p => ((∫ t in (0:ℝ)..p.2,f t)-(∫ t in (0:ℝ)..p.1,f t))/tau := by
    funext p
    rw [J,←intervalIntegral.integral_add_adjacent_intervals
      (cf.intervalIntegrable 0 p.1) (cf.intervalIntegrable p.1 p.2),add_sub_cancel_left]
  rw [e]
  exact (((primitive_c cf 0).comp continuous_snd).sub
    ((primitive_c cf 0).comp continuous_fst)).div_const _

theorem lobe_iff (ck : Continuous k) (a b : ℝ) :
    Lobe k a b ↔ a ≤ b ∧ k a=0 ∧ k b=0 ∧ J a b (hill k)=0 := by
  constructor
  · intro p
    have i := J_eq (f:=hill k) (g:=fun _ => 0) p.ab (fun t h => hill_zero (p.neg t h))
    exact ⟨p.ab,p.left,p.right,by rw [i,J_c];ring⟩
  rintro ⟨h,i,j,m⟩
  refine ⟨h,i,j,?_⟩
  intro t ht
  by_contra! p
  have lt : a < b := h.lt_of_ne (by
    rintro rfl;rw [le_antisymm ht.2 ht.1,i] at p;exact p.false)
  have z := intervalIntegral.integral_pos lt (hill_c ck).continuousOn
    (fun s _ => hill_nn _ s) ⟨t,ht,by rwa [hill_eq p.le]⟩
  exact (div_pos z tp).ne' m

structure Control (k : ℝ → ℝ) (l d : ℝ) : Prop where
  start : 0 ≤ k l
  nn : 0 ≤ d
  bound : ∀ a b, l ≤ a → b ≤ l+tau → Lobe k a b → J a b (dip k) ≤ d
  hit : d=0 ∨ ∃ a b,l ≤ a ∧ b ≤ l+tau ∧ Lobe k a b ∧ J a b (dip k)=d

/-- The largest negative turning mass exists by compactness of pairs of
endpoints. This includes the case of no negative curvature. -/
theorem control (ck : Continuous k) (mk : av k=1) : ∃ l d, Control k l d := by
  have h : ∃ l, 0 ≤ k l := by
    by_contra! e
    have p := av_le ck (continuous_const (y:=(0:ℝ))) (fun s => (e s).le)
    rw [mk,av_c] at p
    norm_num at p
  obtain ⟨l,hl⟩ := h
  let K := {p : ℝ × ℝ | l ≤ p.1 ∧ p.2 ≤ l+tau ∧ Lobe k p.1 p.2}
  have c : IsClosed K := by
    unfold K
    simp only [lobe_iff ck]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          ((isClosed_eq (ck.comp continuous_fst) continuous_const).inter
            ((isClosed_eq (ck.comp continuous_snd) continuous_const).inter
              (isClosed_eq (J_cont (hill_c ck)) continuous_const)))))
  have z : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_Icc
      (s:=Icc l (l+tau)) (t:=Icc l (l+tau))).of_isClosed_subset c ?_
    rintro p ⟨i,j,q⟩
    exact ⟨⟨i,q.ab.trans j⟩,i.trans q.ab,j⟩
  by_cases t : K.Nonempty
  · obtain ⟨⟨a,b⟩,⟨i,j,u⟩,w⟩ := z.exists_isMaxOn t (J_cont (dip_c ck)).continuousOn
    refine ⟨l,J a b (dip k),hl,J_nn u.ab (fun t _ => dip_nn _ t),?_,
      Or.inr ⟨a,b,i,j,u,rfl⟩⟩
    exact fun x y v r m => w (show (x,y)∈K from ⟨v,r,m⟩)
  · exact ⟨l,0,hl,le_rfl,fun a b i j p => False.elim (t ⟨(a,b),i,j,p⟩),Or.inl rfl⟩

theorem Control.total {d : ℝ} (h : Control k l d) (ck : Continuous k)
    (pk : Function.Periodic k tau) : d ≤ av (dip k) := by
  rcases h.hit with rfl|⟨a,b,i,j,_,rfl⟩
  · simpa only [av_c] using av_le continuous_const (dip_c ck) (dip_nn k)
  exact J_inside i j (dip_c ck) (dip_p pk) (dip_nn k)

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.J_cs
#print axioms ClosedSimilarity.OneTurn.glue
#print axioms ClosedSimilarity.OneTurn.control
#print axioms ClosedSimilarity.OneTurn.Control.total
