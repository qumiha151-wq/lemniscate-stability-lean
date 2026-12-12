import Migration.FourierWienerTail

noncomputable section
namespace MigrationGeometry.RestartDuhamel.QuarterHeat

private theorem weighted_ray (f : ℕ→ℝ) (nonneg : ∀j,0≤f j)
    (zero : ∀j,f j≤3/(10:ℝ)^29) (two : ∀j:ℕ,((j:ℝ)+1)^2*f j≤1/(10:ℝ)^23)
    (four : ∀j:ℕ,((j:ℝ)+1)^4*f j≤2*(10:ℝ)^13) :
    Summable (fun j:ℕ=>weight 2048 (j+1)*f j) ∧
      (∑' j:ℕ,weight 2048 (j+1)*f j)≤8/(10:ℝ)^11 := by
  let q := fun j:ℕ=>((j:ℝ)+1)^2*f j
  have posq (j : ℕ) : 0≤q j := mul_nonneg (sq_nonneg _) (nonneg _)
  have hq' (j : ℕ) : ((j:ℝ)+1)^2*q j≤2*(10:ℝ)^13 := by
    rw [show ((j:ℝ)+1)^2*q j=((j:ℝ)+1)^4*f j by dsimp [q];ring]
    exact four j
  obtain ⟨hu,ub⟩:=ray_bound f 1 (by decide) nonneg zero two
  obtain ⟨hs,sb⟩:=ray_bound q (10^18) (by decide) posq two hq'
  let c : ℝ := (2048^2)⁻¹
  have cap (j : ℕ) : weight 2048 (j+1)*f j≤f j+c*q j := by
    rw [weight,max_mul_of_nonneg _ _ (nonneg _),one_mul]
    apply max_le (le_add_of_nonneg_right (mul_nonneg (by norm_num [c]) (posq _)))
    calc _ = c*q j := by dsimp [c,q];ring
         _ ≤ _ := le_add_of_nonneg_left (nonneg _)
  have total := hu.add (hs.mul_left c)
  have pos (j : ℕ) : 0≤weight 2048 (j+1)*f j := mul_nonneg
    (zero_le_one.trans (le_max_left ..)) (nonneg _)
  have weighted:=Summable.of_nonneg_of_le pos cap total
  refine ⟨weighted,(weighted.tsum_le_tsum cap total).trans ?_⟩
  rw [hu.tsum_add (hs.mul_left c),tsum_mul_left]
  have hc : 0≤c := by norm_num [c]
  have z:=add_le_add ub (mul_le_mul_of_nonneg_left sb hc)
  exact z.trans (by norm_num [c])

theorem weighted_integer (f : ℤ→ℝ) (nonneg : ∀n,0≤f n)
    (zero : ∀n,f n≤3/(10:ℝ)^29) (two : ∀n:ℤ,(n:ℝ)^2*f n≤1/(10:ℝ)^23)
    (four : ∀n:ℤ,(n:ℝ)^4*f n≤2*(10:ℝ)^13) :
    Summable (fun n:ℤ=>weight 2048 n*f n) ∧
      (∑' n:ℤ,weight 2048 n*f n)≤2/(10:ℝ)^10 := by
  let g := fun n:ℤ=>weight 2048 n*f n
  have rays (σ : ℤ) (sign : σ=1 ∨ σ= -1) :
      Summable (fun j:ℕ=>g (σ*(j+1))) ∧
        (∑' j:ℕ,g (σ*(j+1)))≤8/(10:ℝ)^11 := by
    rcases sign with rfl|rfl
    · simpa [g] using weighted_ray (fun j:ℕ=>f ((j:ℤ)+1)) (fun _=>nonneg _) (fun _=>zero _)
        (fun j=>by simpa using two ((j:ℤ)+1)) (fun j=>by simpa using four ((j:ℤ)+1))
    · have h2 (j : ℕ) : ((j:ℝ)+1)^2*f (-((j:ℤ)+1))≤1/(10:ℝ)^23 := by
        simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,neg_sq] using two (-((j:ℤ)+1))
      have h4 (j : ℕ) : ((j:ℝ)+1)^4*f (-((j:ℤ)+1))≤2*(10:ℝ)^13 := by
        simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
          show (-((j:ℝ)+1))^4=((j:ℝ)+1)^4 by ring] using four (-((j:ℤ)+1))
      simpa only [g,weight,neg_one_mul,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,neg_sq]
        using weighted_ray (fun j:ℕ=>f (-((j:ℤ)+1))) (fun _=>nonneg _) (fun _=>zero _) h2 h4
  obtain ⟨pos,pb⟩:=rays 1 (Or.inl rfl)
  obtain ⟨neg,nb⟩:=rays (-1) (Or.inr rfl)
  simp only [one_mul] at pos pb
  simp only [neg_one_mul] at neg nb
  have natSum : Summable (fun j:ℕ=>g j) :=
    (summable_nat_add_iff 1).mp (by simpa using pos)
  have both:=natSum.of_nat_of_neg_add_one neg
  refine ⟨both,?_⟩
  change (∑' n:ℤ,g n)≤_
  rw [tsum_of_nat_of_neg_add_one natSum neg,natSum.tsum_eq_zero_add]
  have z : g 0≤3/(10:ℝ)^29 := by simpa [g,weight] using zero 0
  have p : (∑' j:ℕ,g ((j+1:ℕ):ℤ))≤8/(10:ℝ)^11 := by simpa using pb
  linarith only [z,p,nb]

end MigrationGeometry.RestartDuhamel.QuarterHeat
#print axioms MigrationGeometry.RestartDuhamel.QuarterHeat.weighted_integer
