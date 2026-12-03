import SolitonClassification.AxisPackedSound

namespace ClosedSimilarity.AxisReturn.PackedDigits
open SolitonClassification.Rotating
set_option maxHeartbeats 2000000

def Rows.coord (st : Rows) : Fin 6 → Series := ![st.k,st.v,st.p,st.q,st.b,st.angle]

def Rows.Holds (st : Rows) (S : ℤ) (x : ℕ → State) (n : ℕ) : Prop :=
  ∀ i, (st.coord i).Holds n (S*x n i)

lemma Rows.coord_bound {st : Rows} {A : ℤ} {N : ℕ} (h : rowBounds A N st) (i : Fin 6) :
    (st.coord i).bound A (N+1) := by
  simp only [rowBounds, List.all_eq_true] at h
  apply h
  fin_cases i <;> simp [Rows.coord]

lemma realConvolution_scaled (S : ℝ) (x y : ℕ → ℝ) (n : ℕ) :
    realConvolution (fun j => S*x j) (fun j => S*y j) n = S^2*realConvolution x y n := by
  simp only [realConvolution, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma coeff_replicate_zero (m n : ℕ) : coeff (List.replicate m 0) n = 0 := by
  induction m generalizing n with
  | zero => simp [coeff]
  | succ m ih => rw [List.replicate_succ]; cases n <;> simp [coeff, ih]

lemma zero_holds (N n : ℕ) :
    (⟨List.replicate N 0,List.replicate N 0⟩ : Series).Holds n 0 := by
  simp [Series.Holds, coeff_replicate_zero]

lemma identity_holds (S : ℤ) (N n : ℕ) :
    (⟨S*S::List.replicate N 0,List.replicate (N+1) 0⟩ : Series).Holds n
      ((S:ℝ)^2*(if n=0 then 1 else 0)) := by
  cases n <;> simp [Series.Holds, coeff, coeff_replicate_zero, pow_two]

theorem state_coefficients {H A S : ℤ} {N : ℕ} {st : Rows} {sq : Series} {a : State}
    (ok : stateCheck H A S N st sq) (start : st.Holds S (taylorCoeff a) 0) :
    (∀ n ≤ N, st.Holds S (taylorCoeff a) n) ∧
    (∀ n < N, sq.Holds n (S*squareCoeff (taylorCoeff a) n)) := by
  simp only [stateCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ok
  obtain ⟨hA,hS,hH,sB,qB,eSq,eK,eV,eP,eQ,eB,eAngle⟩ := ok
  have walk (n : ℕ) (hn : n≤N) :
      (∀j≤n,st.Holds S (taylorCoeff a) j) ∧
      (∀j<n,sq.Holds j (S*squareCoeff (taylorCoeff a) j)) := by
    induction n with
    | zero => exact ⟨fun j hj => by simpa only [Nat.le_zero.mp hj] using start, by omega⟩
    | succ n ih =>
      obtain ⟨past,squares⟩ := ih (by omega)
      have hn' : n<N := by omega
      have prod (i k : Fin 6) := Series.mul_holds hA (Rows.coord_bound sB i)
        (Rows.coord_bound sB k) le_rfl hH hn' (fun j hj => past j hj i) (fun j hj => past j hj k)
      have sq_n : sq.Holds n (S*squareCoeff (taylorCoeff a) n) := by
        apply Series.enclosed_square hS eSq hn' (prod 0 0)
        rw [realConvolution_scaled]
        simp only [squareCoeff]
        ring
      have sq_past (j : ℕ) (hj : j≤n) : sq.Holds j (S*squareCoeff (taylorCoeff a) j) := by
        rcases lt_or_eq_of_le hj with h|rfl
        · exact squares j h
        · exact sq_n
      have cube := Series.mul_holds hA qB (Rows.coord_bound sB 0) (by omega) hH hn' sq_past
        (fun j hj => past j hj 0)
      have recur (i : Fin 6) := congrFun (taylorCoeff_recurrence a n) i
      simp only [Pi.smul_apply, smul_eq_mul] at recur
      have next : st.Holds S (taylorCoeff a) (n+1) := by
        intro i
        fin_cases i
        · apply Series.enclosed_derivative (by norm_num) eK hn' (Series.scale_holds 8 (past n le_rfl 1))
          have h := recur 0
          simp [realTaylorRHS] at h
          norm_num
          linear_combination (S:ℝ)*h
        · apply Series.enclosed_derivative (by positivity) eV hn' (Series.add_holds
            (Series.scale_holds (-1) cube) (Series.add_holds (Series.scale_holds (-2*S) (past n le_rfl 2))
            (Series.scale_holds (-2) (prod 4 3))))
          have h := recur 1
          simp [realTaylorRHS] at h
          simp only [realConvolution_scaled]
          push_cast
          linear_combination (16*(S:ℝ)^2)*h
        · apply Series.enclosed_derivative hS eP hn' (Series.scale_holds (-1) (prod 0 3))
          have h := recur 2
          simp [realTaylorRHS] at h
          simp only [realConvolution_scaled]
          push_cast
          linear_combination (S:ℝ)^2*h
        · change (st.coord 3).Holds (n+1) (S*taylorCoeff a (n+1) 3)
          apply Series.enclosed_derivative hS eQ hn' (Series.add_holds (identity_holds S N n) (prod 0 2))
          have h := recur 3
          simp [realTaylorRHS] at h
          rw [realConvolution_scaled]
          linear_combination (S:ℝ)^2*h
        · change (st.coord 4).Holds (n+1) (S*taylorCoeff a (n+1) 4)
          apply Series.enclosed_derivative (by norm_num) eB hn' (zero_holds N n)
          have h := recur 4
          change (n+1:ℝ)*taylorCoeff a (n+1) 4 = 0 at h
          simp only [Int.cast_one, one_mul]
          linear_combination (S:ℝ)*h
        · change (st.coord 5).Holds (n+1) (S*taylorCoeff a (n+1) 5)
          apply Series.enclosed_derivative (by norm_num) eAngle hn' (past n le_rfl 0)
          have h := recur 5
          simp [realTaylorRHS] at h
          norm_num
          linear_combination (S:ℝ)*h
      refine ⟨?_,fun j hj => sq_past j (by omega)⟩
      intro j hj
      rcases lt_or_eq_of_le hj with h|rfl
      · exact past j (by omega)
      · exact next
  exact walk N le_rfl

#print axioms state_coefficients
end ClosedSimilarity.AxisReturn.PackedDigits
