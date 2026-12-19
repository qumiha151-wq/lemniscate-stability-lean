import SolitonClassification.OneTurn.Peak

/-! # Sharp fourth moment and the tangent form of the one-dimensional Nash inequality -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped ContDiff Topology
open ClosedSimilarity.Turning
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

namespace ClosedSimilarity.OneTurn


variable {a b d l : ℝ} {k v A : ℝ → ℝ}

theorem nash_algebra {M m y q : ℝ} (hy : 0 ≤ y) (hq : 0 ≤ q) (bound : y ≤ M*m)
    (s : M^4 ≤ 64*(M*m-y)*q) :
    4*y^3 ≤ 27*m^4*q := by
  by_cases p : M*m-y ≤ 0
  · have t : M=0 := by
      by_contra h
      have r := mul_nonpos_of_nonpos_of_nonneg (show 64*(M*m-y) ≤ 0 by linarith only [p]) hq
      exact (show 0 < M^4 from by positivity).not_ge (s.trans r)
    rw [t] at bound
    have y0 : y=0 := by linarith only [hy,bound]
    rw [y0]
    linarith only [mul_nonneg (show 0 ≤ m^4 by positivity) hq]
  apply le_of_mul_le_mul_left _ (show 0<M*m-y from lt_of_not_ge p)
  have aux : 0 ≤ (3*(M*m)-4*y)^2*(3*(M*m)^2+8*(M*m)*y+16*y^2) := by
    have nn : 0 ≤ M*m := by linarith only [lt_of_not_ge p,hy]
    positivity
  linarith only [aux,mul_le_mul_of_nonneg_right s (show 0 ≤ m^4 by positivity)]

theorem tangent {m y q x : ℝ} (hm : 0 ≤ m) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (cap : m ≤ d) (hx : 0 ≤ x) (s : 4*y^3 ≤ 27*m^4*q) :
    4*(3*x^2*y-2*x^3*m) ≤ 27*d^2*q := by
  rcases hm.eq_or_lt with w|w
  · rw [←w] at s ⊢
    have yz : y=0 := by
      by_contra p
      have h := pow_pos (hy.lt_of_ne (Ne.symm p)) 3
      linarith only [s,h]
    rw [yz];nlinarith only [mul_nonneg (sq_nonneg d) hq]
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm cap 2)
    (show 0 ≤ m^2*q by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos w)
  linarith only [s,j,show 0 ≤ (y-x*m)^2*(y+2*x*m) by positivity]

theorem Lobe.maximal (p : Lobe k a b) (ck : Continuous k) :
    ∃ z∈Icc a b,∀ s∈Icc a b,-k s ≤ -k z := by
  obtain ⟨z,hz,m⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr p.ab) ck.neg.continuousOn
  exact ⟨z,hz,fun _ h => m h⟩

theorem Lobe.deriv_nn (p : Lobe k a b) (j : Jet k v A) :
    0 ≤ J a b (fun t => dip k t*A t) := by
  rw [p.parts j]
  exact J_nn p.ab (fun _ _ => sq_nonneg _)

theorem Lobe.both (p : Lobe k a b) (j : Jet k v A) :
    let m := J a b (dip k)
    let y := J a b (fun s => dip k s^2)
    let q := J a b (fun s => dip k s*A s)
    J a b (fun s => dip k s^4) ≤ 9*m^2*q ∧ 4*y^3 ≤ 27*m^4*q := by
  obtain ⟨z,hz,mx⟩ := p.maximal j.ck
  have hp : 0 ≤ -k z := neg_nonneg.mpr (p.neg z hz)
  have c := dip_c j.ck
  have qn := p.deriv_nn j
  have s := p.traverse (g:=fun s => (-k z)^3*dip k s-dip k s^4) j hz
    (show Continuous (arc4 (-k z)) by unfold arc4;fun_prop)
    (by rw [arc4_area hp];positivity) (by fun_prop) (by
      intro t ht
      have nn := neg_nonneg.mpr (p.neg t ht)
      have bs := sub_nonneg.mpr (pow_le_pow_left₀ nn (mx t ht) 3)
      rw [arc4,sq_sqrt (mul_nonneg nn bs),dip_eq (p.neg t ht)]
      exact le_of_eq (by ring))
  have t := p.traverse (g:=fun s => (-k z)*dip k s-dip k s^2) j hz
    (show Continuous (arc2 (-k z)) by unfold arc2;fun_prop)
    (by rw [arc2_area hp];positivity) (by fun_prop) (by
      intro t ht
      have nn := neg_nonneg.mpr (p.neg t ht)
      rw [arc2,sq_sqrt (mul_nonneg nn (sub_nonneg.mpr (mx t ht))),dip_eq (p.neg t ht)]
      exact le_of_eq (by ring))
  rw [arc4_area hp,J_sub (by fun_prop) (by fun_prop),J_mul] at s
  rw [arc2_area hp,J_sub (by fun_prop) (by fun_prop),J_mul] at t
  dsimp only
  constructor
  · rcases qn.eq_or_lt with e|e
    · have n : -k z=0 := by
        rw [←e] at s
        by_contra h
        have f := pow_pos (hp.lt_of_ne (Ne.symm h)) 6
        linarith only [f,s]
      have m : J a b (fun s => dip k s^4)=J a b (fun _ => 0) := by
        apply J_eq p.ab
        intro x hx
        have kx : -k x=0 := ((mx x hx).trans_eq n).antisymm (neg_nonneg.mpr (p.neg x hx))
        rw [dip_eq (p.neg x hx),kx];norm_num
      rw [m,J_c,←e];simp
    apply le_of_mul_le_mul_right _ e
    linarith only [s,sq_nonneg ((-k z)^3-18*J a b (dip k)*J a b (fun s => dip k s*A s))]
  · apply nash_algebra (M:=-k z) (J_nn p.ab (fun _ _ => sq_nonneg _)) qn _ (by linarith only [t])
    rw [←J_mul]
    apply J_le p.ab (by fun_prop) (by fun_prop)
    intro x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by rw [dip_eq (p.neg x hx)];exact mx x hx) (dip_nn k x)

def slopeMass (k A : ℝ → ℝ) (s : ℝ) := dip k s*A s

theorem slopeMass_c (j : Jet k v A) : Continuous (slopeMass k A) := (dip_c j.ck).mul j.ca
theorem slopeMass_p (j : Jet k v A) : Function.Periodic (slopeMass k A) tau :=
  (dip_p j.pk).mul j.pa

theorem slopeMass_nn (j : Jet k v A) (h : a ≤ b) (ka : 0 ≤ k a) (kb : 0 ≤ k b) :
    0 ≤ J a b (slopeMass k A) := by
  apply glue j.ck (slopeMass_c j) h ka kb
  · intro t ht;rw [slopeMass,dip_zero ht,zero_mul]
  exact fun _ _ _ _ p => p.deriv_nn j

theorem Control.deriv_nn (h : Control k l d) (j : Jet k v A) :
    0 ≤ av (slopeMass k A) := by
  rw [←J_period l (slopeMass_p j)]
  exact slopeMass_nn j (le_add_of_nonneg_right tp.le) h.start (by rw [j.pk l];exact h.start)

theorem Control.compare (h : Control k l d) (j : Jet k v A) (i : l ≤ a)
    (e : b ≤ l+tau) (p : Lobe k a b) :
    J a b (fun t => dip k t*A t) ≤ av (slopeMass k A) := by
  rw [←J_period l (slopeMass_p j),←J_join (a:=l) (b:=b) (slopeMass_c j),
    ←J_join (a:=l) (b:=a) (slopeMass_c j)]
  exact (le_add_of_nonneg_left (slopeMass_nn j i h.start p.left.ge)).trans
    (le_add_of_nonneg_right (slopeMass_nn j e p.right.ge (by rw [j.pk l];exact h.start)))

theorem Control.globalize {f : ℝ → ℝ} (h : Control k l d) (ck : Continuous k)
    (pk : Function.Periodic k tau) (cf : Continuous f) (pf : Function.Periodic f tau)
    (off : ∀ t,0 ≤ k t → 0 ≤ f t)
    (each : ∀ a b,Lobe k a b → J a b (dip k) ≤ d → 0 ≤ J a b f) :
    0 ≤ av f := by
  rw [←J_period l pf]
  exact glue ck cf (le_add_of_nonneg_right tp.le) h.start (by rw [pk l];exact h.start) off
    (fun a b i j p => each a b p (h.bound a b i j p))

theorem Control.fourth (h : Control k l d) (j : Jet k v A) :
    av (fun t => dip k t^4) ≤ 9*d^2*av (slopeMass k A) := by
  have c := dip_c j.ck
  have cQ := slopeMass_c j
  have p := h.globalize (f:=fun t => 9*d^2*slopeMass k A t-dip k t^4) j.ck j.pk
    (by fun_prop) (by intro t;dsimp only;rw [slopeMass_p j t,dip_p j.pk t])
  suffices z : 0 ≤ av (fun t => 9*d^2*slopeMass k A t-dip k t^4) by
    rwa [av_sub (by fun_prop) (by fun_prop),av_sm,sub_nonneg] at z
  apply p
  · intro t ht;simp [slopeMass,dip_zero ht]
  intro a b i cap
  rw [J_sub (by fun_prop) (by fun_prop),J_mul,sub_nonneg]
  exact (i.both j).1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (J_nn i.ab (fun s _ => dip_nn _ s)) cap 2)
      (by norm_num)) (i.deriv_nn j))

/-- A tangent to the cubic yields a bound linear in the local integrals.
This is what permits gluing the Nash inequality without a sequence of lobes. -/
theorem Control.nash (h : Control k l d) (j : Jet k v A) {x : ℝ} (hx : 0 ≤ x) :
    4*(3*x^2*av (fun s => dip k s^2)-2*x^3*av (dip k)) ≤ 27*d^2*av (slopeMass k A) := by
  have c := dip_c j.ck
  have cQ := slopeMass_c j
  let f (t : ℝ) := 27*d^2*slopeMass k A t-4*(3*x^2*dip k t^2-2*x^3*dip k t)
  have p := h.globalize (f:=f) j.ck j.pk (by unfold f;fun_prop)
    (by intro t;unfold f;rw [slopeMass_p j t,dip_p j.pk t])
  suffices z : 0 ≤ av f by
    unfold f at z
    rwa [av_sub (by fun_prop) (by fun_prop),av_sm,av_sm,
      av_sub (by fun_prop) (by fun_prop),av_sm,av_sm,sub_nonneg] at z
  apply p
  · intro t ht;simp [f,slopeMass,dip_zero ht]
  intro a b i cap
  unfold f
  rw [J_sub (by fun_prop) (by fun_prop),J_mul,J_mul,
    J_sub (by fun_prop) (by fun_prop),J_mul,J_mul,sub_nonneg]
  exact tangent (J_nn i.ab (fun s _ => dip_nn _ s)) (J_nn i.ab (fun s _ => sq_nonneg _))
    (i.deriv_nn j) cap hx (i.both j).2

end ClosedSimilarity.OneTurn

#print axioms ClosedSimilarity.OneTurn.Lobe.both
#print axioms ClosedSimilarity.OneTurn.Control.compare
#print axioms ClosedSimilarity.OneTurn.Control.fourth
#print axioms ClosedSimilarity.OneTurn.Control.nash
