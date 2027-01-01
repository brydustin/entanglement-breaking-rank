theory Two_Rotations
  imports Contraction Sign_Matrix_Six
begin

section \<open>Two antisymmetric orthogonal matrices with constant products\<close>

lemma four_opposite_signs:
  fixes a b c d :: real
  assumes nz: "a \<noteq> 0" "b \<noteq> 0" "c \<noteq> 0" "d \<noteq> 0" and s: "a + b + c + d = 0" and r: "1 / a + 1 / b + 1 / c + 1 / d = 0"
  shows "sgn a + sgn b + sgn c + sgn d = 0"
proof -
  have "b * c * d + a * c * d + a * b * d + a * b * c = a * b * c * d * (1 / a + 1 / b + 1 / c + 1 / d)"
    using nz by (simp add: field_simps)
  hence "b * c * d + a * c * d + a * b * d + a * b * c = 0" unfolding r by simp
  hence "(a + b) * ((a + c) * (a + d)) = 0" using s by algebra
  hence "a = - b \<and> c = - d \<or> a = - c \<and> b = - d \<or> a = - d \<and> b = - c" using s by auto
  thus ?thesis by (elim disjE conjE) (simp_all add: sgn_minus)
qed

theorem no_two_rotations:
  fixes J K :: "6 \<Rightarrow> 6 \<Rightarrow> real"
  assumes a: "\<And>i j. J j i = - J i j" and t: "\<tau> \<noteq> 0" and JK: "\<And>i j. i \<noteq> j \<Longrightarrow> J i j * K i j = \<tau>"
    and oJ: "\<And>i j. i \<noteq> j \<Longrightarrow> (\<Sum>k\<in>UNIV. J i k * J j k) = 0" and oK: "\<And>i j. i \<noteq> j \<Longrightarrow> (\<Sum>k\<in>UNIV. K i k * K j k) = 0"
    and K0: "\<And>i. K i i = 0"
  shows False
proof -
  have J0: "J i i = 0" for i using a[of i i] by simp
  have nz: "J i j \<noteq> 0" if "i \<noteq> j" for i j using JK[OF that] t by auto
  have sg: "(\<Sum>k\<in>UNIV. sgn (J i k) * sgn (J j k)) = 0" if ij: "i \<noteq> j" for i j
  proof -
    let ?S = "UNIV - {i, j}"
    have "card ?S = 4" using ij by (simp add: card_Diff_subset)
    then obtain x y z w where S: "?S = {x, y, z, w}" and d: "x \<noteq> y" "x \<noteq> z" "x \<noteq> w" "y \<noteq> z" "y \<noteq> w" "z \<noteq> w"
      by (auto simp: card_Suc_eq eval_nat_numeral)
    have ne: "k \<noteq> i \<and> k \<noteq> j" if "k \<in> {x, y, z, w}" for k using that unfolding S[symmetric] by blast
    have four: "(\<Sum>k\<in>UNIV. F k) = F x + F y + F z + F w" if "F i = 0" "F j = 0" for F :: "6 \<Rightarrow> real"
    proof -
      have "(\<Sum>k\<in>UNIV. F k) = (\<Sum>k\<in>?S. F k)" by (rule sum.mono_neutral_right) (use that in auto)
      thus ?thesis unfolding S using d by (simp add: add.assoc)
    qed
    define p where "p k = J i k * J j k" for k
    have pn: "p k \<noteq> 0" if "k \<in> {x, y, z, w}" for k using nz[of i k] nz[of j k] ne[OF that] unfolding p_def by auto
    have q: "K i k * K j k = \<tau>\<^sup>2 * (1 / p k)" if k: "k \<in> {x, y, z, w}" for k
    proof -
      have "p k * (K i k * K j k) = (J i k * K i k) * (J j k * K j k)" by (simp add: p_def)
      also have "\<dots> = \<tau>\<^sup>2" using JK[of i k] JK[of j k] ne[OF k] by (auto simp: power2_eq_square)
      finally show ?thesis using pn[OF k] by (simp add: field_simps)
    qed
    have "p x + p y + p z + p w = 0" using oJ[OF ij] four[of "\<lambda>k. J i k * J j k"] J0 unfolding p_def by simp
    moreover have "\<tau>\<^sup>2 * (1 / p x + 1 / p y + 1 / p z + 1 / p w) = 0"
      using oK[OF ij] four[of "\<lambda>k. K i k * K j k"] K0 q[of x] q[of y] q[of z] q[of w] by (simp add: distrib_left)
    hence "1 / p x + 1 / p y + 1 / p z + 1 / p w = 0" using t by (simp only: mult_eq_0_iff) simp
    ultimately have "sgn (p x) + sgn (p y) + sgn (p z) + sgn (p w) = 0" using pn by (intro four_opposite_signs) simp_all
    thus ?thesis using four[of "\<lambda>k. sgn (J i k) * sgn (J j k)"] J0 unfolding p_def sgn_mult by simp
  qed
  obtain \<phi> :: "nat \<Rightarrow> 6" where \<phi>: "bij_betw \<phi> {0..<6} UNIV" using ex_bij_betw_nat_finite[of "UNIV :: 6 set"] by auto
  have inj: "\<phi> m = \<phi> n \<longleftrightarrow> m = n" if "m < 6" "n < 6" for m n using \<phi> that unfolding bij_betw_def inj_on_def by auto
  define I where "I x = (if x > 0 then 1 else if x < 0 then - 1 else 0 :: int)" for x :: real
  have I: "real_of_int (I x) = sgn x" for x by (simp add: I_def)
  define T where "T m n = I (J (\<phi> m) (\<phi> n))" for m n
  have "sign_matrix T"
    unfolding sign_matrix_def
  proof (intro conjI allI impI)
    show "T m m = 0" for m by (simp add: T_def I_def J0)
    show "T n m = - T m n" for m n unfolding T_def I_def a[of "\<phi> n" "\<phi> m"] by simp
    show "T m n = 1 \<or> T m n = - 1" if "m < 6" "n < 6" "m \<noteq> n" for m n using nz[of "\<phi> m" "\<phi> n"] inj that unfolding T_def I_def by auto
  qed
  moreover have "(\<Sum>k<6. T m k * T n k) = 0" if mn: "m < 6" "n < 6" "m \<noteq> n" for m n
  proof -
    have "real_of_int (\<Sum>k<6. T m k * T n k) = (\<Sum>k\<in>{0..<6}. sgn (J (\<phi> m) (\<phi> k)) * sgn (J (\<phi> n) (\<phi> k)))" by (simp add: T_def I lessThan_atLeast0)
    also have "\<dots> = (\<Sum>k\<in>UNIV. sgn (J (\<phi> m) k) * sgn (J (\<phi> n) k))" by (rule sum.reindex_bij_betw[OF \<phi>])
    also have "\<dots> = 0" by (rule sg) (use inj mn in blast)
    finally show ?thesis by (simp only: of_int_eq_0_iff)
  qed
  ultimately show False by (rule no_orthogonal_sign_matrix)
qed

end
