theory Isometry_Pairs
  imports "HOL-Analysis.Analysis"
begin

section \<open>Two isometries into a space of twice the dimension\<close>

text \<open>Let $V_1,V_2$ be $2m\times m$ matrices.  If the $2m\times 2m$ matrix $(V_1\;V_2)$ has the Gram
matrix $G$ and $GK=cI$, then $(V_1\;V_2)\,K\,(V_1\;V_2)^*=cI$.  For $c\ne0$ this holds because a
one-sided inverse is two-sided, and for $c=0$ both sides vanish.\<close>

definition adj :: "complex ^ 'n ^ 'm \<Rightarrow> complex ^ 'm ^ 'n" where
  "adj A = (\<chi> i j. cnj (A $ j $ i))"

lemma adj_adj [simp]: "adj (adj A) = A"
  by (simp add: adj_def vec_eq_iff)

lemma adj_add: "adj (A + B) = adj A + adj B"
  by (simp add: adj_def vec_eq_iff)

lemma adj_mult: "adj (A ** B) = adj B ** adj A"
  by (simp add: adj_def matrix_matrix_mult_def vec_eq_iff mult.commute)

lemma matrix_mult_add_right_distrib:
  fixes A B :: "complex ^ 'm::finite ^ 'n" and C :: "complex ^ 'k ^ 'm"
  shows "(A + B) ** C = A ** C + B ** C"
  by (simp add: matrix_matrix_mult_def vec_eq_iff distrib_right sum.distrib)

lemma adj_mult_self_zero:
  fixes A :: "complex ^ 'n::finite ^ 'm::finite"
  assumes "adj A ** A = 0"
  shows "A = 0"
proof -
  have "A $ i $ j = 0" for i j
  proof -
    have "(\<Sum>i\<in>UNIV. cnj (A $ i $ j) * A $ i $ j) = 0"
      using arg_cong[OF assms, of "\<lambda>M. M $ j $ j"] by (simp add: adj_def matrix_matrix_mult_def)
    hence "complex_of_real (\<Sum>i\<in>UNIV. (cmod (A $ i $ j))\<^sup>2) = 0"
      by (simp only: of_real_sum complex_norm_square mult.commute)
    hence "(\<Sum>i\<in>UNIV. (cmod (A $ i $ j))\<^sup>2) = 0" by (simp only: of_real_eq_0_iff)
    thus ?thesis by (simp add: sum_nonneg_eq_0_iff)
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

lemma left_inverse_imp_right_inverse_card:
  fixes A :: "complex ^ 'n::finite ^ 'm::finite" and B :: "complex ^ 'm ^ 'n"
  assumes card: "CARD('m) = CARD('n)" and BA: "B ** A = mat 1"
  shows "A ** B = mat 1"
proof -
  obtain h :: "'n \<Rightarrow> 'm" where h: "bij h"
    using finite_same_card_bij[of "UNIV :: 'n set" "UNIV :: 'm set"] card by auto
  define A' :: "complex ^ 'n ^ 'n" where "A' = (\<chi> i j. A $ h i $ j)"
  define B' :: "complex ^ 'n ^ 'n" where "B' = (\<chi> j i. B $ j $ h i)"
  have "B' ** A' = B ** A"
    unfolding A'_def B'_def matrix_matrix_mult_def vec_eq_iff
    by (auto intro!: sum.reindex_bij_betw[OF h, of "\<lambda>k. B $ i $ k * A $ k $ j" for i j])
  hence "A' ** B' = mat 1" using BA by (simp add: matrix_left_right_inverse)
  hence e: "(\<Sum>k\<in>UNIV. A $ h i $ k * B $ k $ h j) = (if i = j then 1 else 0)" for i j
    by (simp add: A'_def B'_def matrix_matrix_mult_def mat_def vec_eq_iff)
  show ?thesis
  proof -
    have "(\<Sum>k\<in>UNIV. A $ p $ k * B $ k $ q) = (if p = q then 1 else 0)" for p q
    proof -
      obtain i j where ij: "p = h i" "q = h j" using bij_is_surj[OF h] by (metis surjD)
      show ?thesis unfolding ij e using bij_is_inj[OF h] by (simp add: inj_eq)
    qed
    thus ?thesis by (simp add: matrix_matrix_mult_def mat_def vec_eq_iff)
  qed
qed

lemma isometry_pair:
  fixes V1 V2 W1 W2 :: "complex ^ 'm::finite ^ 'n::finite"
  assumes card: "CARD('n) = 2 * CARD('m)"
    and W1: "W1 = V1 ** P + V2 ** Q" and W2: "W2 = V1 ** Q + V2 ** P"
    and herm: "adj P = P" "adj Q = Q"
    and g11: "adj V1 ** W1 = mat c" and g12: "adj V1 ** W2 = 0"
    and g21: "adj V2 ** W1 = 0" and g22: "adj V2 ** W2 = mat c"
  shows "W1 ** adj V1 + W2 ** adj V2 = mat c"
proof (cases "c = 0")
  case True
  have "adj W1 ** W1 = P ** (adj V1 ** W1) + Q ** (adj V2 ** W1)"
    unfolding W1 adj_add adj_mult herm by (simp only: matrix_mult_add_right_distrib matrix_mul_assoc)
  hence "adj W1 ** W1 = 0" unfolding g11 g21 True mat_0 by simp
  hence 1: "W1 = 0" by (rule adj_mult_self_zero)
  have "adj W2 ** W2 = Q ** (adj V1 ** W2) + P ** (adj V2 ** W2)"
    unfolding W2 adj_add adj_mult herm by (simp only: matrix_mult_add_right_distrib matrix_mul_assoc)
  hence "adj W2 ** W2 = 0" unfolding g12 g22 True mat_0 by simp
  hence 2: "W2 = 0" by (rule adj_mult_self_zero)
  show ?thesis unfolding 1 2 True by (simp add: mat_0)
next
  case False
  define A :: "complex ^ ('m + 'm) ^ 'n" where
    "A = (\<chi> i p. case p of Inl a \<Rightarrow> W1 $ i $ a | Inr a \<Rightarrow> W2 $ i $ a)"
  define B :: "complex ^ 'n ^ ('m + 'm)" where
    "B = (\<chi> p i. (case p of Inl a \<Rightarrow> cnj (V1 $ i $ a) | Inr a \<Rightarrow> cnj (V2 $ i $ a)) / c)"
  have sum_plus: "(\<Sum>p\<in>UNIV. h p) = (\<Sum>a\<in>UNIV. h (Inl a)) + (\<Sum>a\<in>UNIV. h (Inr a))"
    for h :: "'m + 'm \<Rightarrow> complex"
    by (simp add: UNIV_Plus_UNIV[symmetric] sum.Plus del: UNIV_Plus_UNIV)
  have g: "(\<Sum>i\<in>UNIV. cnj (V1 $ i $ a) * W1 $ i $ b) = (if a = b then c else 0)"
    "(\<Sum>i\<in>UNIV. cnj (V1 $ i $ a) * W2 $ i $ b) = 0"
    "(\<Sum>i\<in>UNIV. cnj (V2 $ i $ a) * W1 $ i $ b) = 0"
    "(\<Sum>i\<in>UNIV. cnj (V2 $ i $ a) * W2 $ i $ b) = (if a = b then c else 0)" for a b
    using g11 g12 g21 g22 by (simp_all add: adj_def matrix_matrix_mult_def mat_def vec_eq_iff)
  have "(\<Sum>i\<in>UNIV. B $ p $ i * A $ i $ q) = (if p = q then 1 else 0)" for p q
    using False by (cases p; cases q) (simp_all add: A_def B_def g flip: sum_divide_distrib)
  hence "B ** A = mat 1" by (simp add: matrix_matrix_mult_def mat_def vec_eq_iff)
  hence "A ** B = mat 1" by (rule left_inverse_imp_right_inverse_card[rotated]) (simp add: card)
  hence "(\<Sum>a\<in>UNIV. W1 $ i $ a * cnj (V1 $ j $ a)) + (\<Sum>a\<in>UNIV. W2 $ i $ a * cnj (V2 $ j $ a))
      = (if i = j then c else 0)" for i j
    using False by (simp add: A_def B_def matrix_matrix_mult_def mat_def vec_eq_iff sum_plus
        flip: sum_divide_distrib add_divide_distrib) (simp add: field_simps split: if_splits)
  thus ?thesis by (simp add: adj_def matrix_matrix_mult_def mat_def vec_eq_iff)
qed

text \<open>A third isometry $V_3$, written with its products $T_a=V_3^*V_a$.\<close>

lemma isometry_triple:
  fixes V1 V2 V3 :: "complex ^ 'm::finite ^ 'n::finite"
  assumes card: "CARD('n) = 2 * CARD('m)" and herm: "adj P = P" "adj Q = Q"
    and V: "adj V1 ** V1 = mat 1" "adj V2 ** V2 = mat 1" "adj V3 ** V3 = mat 1"
    and Z: "adj V1 ** V2 = Z" "adj Z = Z"
    and PQ: "P + Z ** Q = mat c" "Q + Z ** P = 0"
    and T1: "T1 = adj V3 ** V1" and T2: "T2 = adj V3 ** V2"
  shows "T1 ** P ** adj T1 + T2 ** Q ** adj T1 + T1 ** Q ** adj T2 + T2 ** P ** adj T2 = mat c"
proof -
  have Z': "adj V2 ** V1 = Z" using arg_cong[OF Z(1), of adj] Z(2) by (simp add: adj_mult)
  have "(V1 ** P + V2 ** Q) ** adj V1 + (V1 ** Q + V2 ** P) ** adj V2 = mat c"
  proof (rule isometry_pair[OF card refl refl herm])
    show "adj V1 ** (V1 ** P + V2 ** Q) = mat c"
      using PQ(1) by (simp add: matrix_add_ldistrib matrix_mul_assoc V Z)
    show "adj V1 ** (V1 ** Q + V2 ** P) = 0"
      using PQ(2) by (simp add: matrix_add_ldistrib matrix_mul_assoc V Z)
    show "adj V2 ** (V1 ** P + V2 ** Q) = 0"
      using PQ(2) by (simp add: matrix_add_ldistrib matrix_mul_assoc V Z' add.commute)
    show "adj V2 ** (V1 ** Q + V2 ** P) = mat c"
      using PQ(1) by (simp add: matrix_add_ldistrib matrix_mul_assoc V Z' add.commute)
  qed
  hence "adj V3 ** ((V1 ** P + V2 ** Q) ** adj V1 + (V1 ** Q + V2 ** P) ** adj V2) ** V3
      = adj V3 ** mat c ** V3" by simp
  also have "adj V3 ** mat c ** V3 = mat c"
  proof -
    have "adj V3 ** mat c ** V3 = mat c ** (adj V3 ** V3)"
      by (simp add: matrix_matrix_mult_def mat_def vec_eq_iff if_distrib if_distribR
          sum.delta sum.delta' sum_distrib_left mult_ac cong: if_cong)
    thus ?thesis by (simp add: V)
  qed
  finally show ?thesis
    unfolding T1 T2 by (simp add: adj_mult matrix_add_ldistrib matrix_mult_add_right_distrib matrix_mul_assoc add_ac)
qed

end
