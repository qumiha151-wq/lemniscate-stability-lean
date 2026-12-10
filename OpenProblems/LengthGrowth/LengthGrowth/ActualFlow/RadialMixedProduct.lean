import LengthGrowth.ActualFlow.RadialWienerAlgebra

noncomputable section
namespace LengthGrowth.RadialWiener.Coefficients

def pairOutput (a b : ℤ → ℂ) := groupedCoefficient (fun p : ℤ×ℤ => p.1+p.2)
  (fun p => a p.1*b p.2)

theorem pair_integral {a b : ℤ → ℂ} (sa : Summable (fun n => ‖a n‖))
    (sb : Summable (fun n => ‖b n‖)) (n : ℤ) :
    coeff (fun x => field a x*field b x) n=pairOutput a b n := by
  let idx := fun p : ℤ×ℤ => p.1+p.2
  let c := fun p : ℤ×ℤ => a p.1*b p.2
  have sc : Summable (fun p => ‖c p‖) := by
    simpa only [c,norm_mul] using sa.mul_of_nonneg sb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have sg := grouped_weighted_bound idx (fun _ => (1:ℝ)) (fun _ => le_rfl) c (by simpa using sc)
  have so : Summable (fun i => ‖pairOutput a b i‖) := by simpa [pairOutput,idx,c] using sg.1
  have eq (x : ℝ) : field a x*field b x=field (pairOutput a b) x := by
    let g := fun p : ℤ×ℤ => c p * wave (idx p) x
    have sn : Summable (fun p => ‖g p‖) := by simpa only [g,norm_mul,norm_wave,mul_one] using sc
    let e := Equiv.sigmaFiberEquiv idx
    have group : HasSum (fun m => ∑'p:{p // idx p=m}, g p.val) (∑'p,g p) :=
      (e.hasSum_iff.mpr sn.of_norm.hasSum).sigma (fun m => (sn.of_norm.subtype _).hasSum)
    have fiber (m : ℤ) : (∑'p:{p // idx p=m}, g p.val)=pairOutput a b m*wave m x := by
      change _=(∑'p:{p // idx p=m}, c p.val)*wave m x
      rw [←tsum_mul_right];apply tsum_congr;intro p
      dsimp only [g];rw [p.property]
    simp_rw [fiber] at group
    rw [show field (pairOutput a b) x=(∑'p,g p) from group.tsum_eq]
    have sa' : Summable (fun p => ‖a p*wave p x‖) := by simpa only [norm_mul,norm_wave,mul_one] using sa
    have sb' : Summable (fun p => ‖b p*wave p x‖) := by simpa only [norm_mul,norm_wave,mul_one] using sb
    rw [field,field,tsum_mul_tsum_of_summable_norm sa' sb']
    apply tsum_congr;intro p
    dsimp [g,c,idx];rw [wave_add];ring
  rw [funext eq,coeff_field so]

private theorem pair_sum (A B : ℤ → ℝ) (sa : Summable A) (sb : Summable B)
    (pa : ∀n,0≤A n) (pb : ∀n,0≤B n) :
    HasSum (fun p : ℤ×ℤ => A p.1*B p.2) ((∑'n,A n)*(∑'n,B n)) := by
  have s := sa.mul_of_nonneg sb pa pb
  rw [sa.tsum_mul_tsum sb s];exact s.hasSum

/-- The asymmetric estimate for physical multiplication keeps the full
spatial derivative off one of the two factors in each summand. -/
theorem mixed_product (m : ℝ) {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (pf : Function.Periodic f period) (pg : Function.Periodic g period)
    (sf0 : hasMoment m 0 f) (sf1 : hasMoment m 1 f) (sg0 : hasMoment m 0 g) (sg1 : hasMoment m 1 g) :
    (hasMoment m 0 (fun x => f x*g x) ∧ hasMoment m 1 (fun x => f x*g x)) ∧
    moment m 0 (fun x => f x*g x) ≤ moment m 0 f*moment m 0 g ∧
    moment m 1 (fun x => f x*g x) ≤ moment m 1 f*moment m 0 g + moment m 0 f*moment m 1 g := by
  let a := coeff f
  let b := coeff g
  let w := fun n => weight (coverFreq m n)
  have wp (n) : 0≤w n := by dsimp [w,weight];positivity
  have one (n) : 1≤w n := by dsimp [w,weight];linarith [abs_nonneg (coverFreq m n)]
  have sa : Summable (fun n => ‖a n‖) := by simpa [hasMoment,a] using sf0
  have sb : Summable (fun n => ‖b n‖) := by simpa [hasMoment,b] using sg0
  have sa1 : Summable (fun n => w n*‖a n‖) := by simpa [hasMoment,w,a] using sf1
  have sb1 : Summable (fun n => w n*‖b n‖) := by simpa [hasMoment,w,b] using sg1
  have fa (x) : f x=field a x := invert_coeff f cf pf sa x
  have fb (x) : g x=field b x := invert_coeff g cg pg sb x
  have prod (n) : coeff (fun x=>f x*g x) n=pairOutput a b n := by
    rw [show (fun x=>f x*g x)=(fun x=>field a x*field b x) by funext x;rw [←fa,←fb]]
    exact pair_integral sa sb n
  let idx := fun p : ℤ×ℤ => p.1+p.2
  let c := fun p : ℤ×ℤ => a p.1*b p.2
  have h0 := pair_sum _ _ sa sb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h10 := pair_sum _ _ sa1 sb (fun n => mul_nonneg (wp n) (norm_nonneg _)) (fun _ => norm_nonneg _)
  have h01 := pair_sum _ _ sa sb1 (fun _ => norm_nonneg _) (fun n => mul_nonneg (wp n) (norm_nonneg _))
  have bound (p : ℤ×ℤ) : w (idx p)*‖c p‖ ≤ (w p.1*‖a p.1‖)*‖b p.2‖+‖a p.1‖*(w p.2*‖b p.2‖) := by
    have ws : w (idx p)≤w p.1+w p.2 := by
      dsimp [w,weight,coverFreq,idx]
      rw [Int.cast_add,add_div]
      linarith [abs_add_le ((p.1:ℝ)/m) ((p.2:ℝ)/m)]
    dsimp [c];rw [norm_mul]
    nlinarith only [mul_le_mul_of_nonneg_right ws (mul_nonneg (norm_nonneg (a p.1)) (norm_nonneg (b p.2)))]
  have s1 := Summable.of_nonneg_of_le (fun p => mul_nonneg (wp (idx p)) (norm_nonneg (c p))) bound (h10.add h01).summable
  have g0 := grouped_weighted_bound idx (fun _ => (1:ℝ)) (fun _ => le_rfl) c (by
    simpa only [c,norm_mul,one_mul] using h0.summable)
  have g1 := grouped_weighted_bound idx w one c s1
  have zero := g0.2.trans_eq (by simpa only [c,norm_mul,one_mul] using h0.tsum_eq)
  have first := g1.2.trans ((s1.tsum_le_tsum bound (h10.add h01).summable).trans_eq (h10.add h01).tsum_eq)
  simp only [hasMoment,moment,prod,pow_zero,pow_one,one_mul]
  exact ⟨⟨by simpa only [one_mul,idx,c,pairOutput] using g0.1,g1.1⟩,
    by simpa only [one_mul,idx,c,pairOutput,a,b] using zero,first⟩

end LengthGrowth.RadialWiener.Coefficients
#print axioms LengthGrowth.RadialWiener.Coefficients.mixed_product
