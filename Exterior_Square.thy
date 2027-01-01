theory Exterior_Square
  imports Planes_Do_Not_Meet
begin

section \<open>The minors of a plane\<close>

text \<open>An isometry $V:\mathbb C^2\to\mathbb C^4$ gives the vector \<open>wedge V\<close> of its six $2\times2$
minors.  The coordinates in $\mathbb C^6$ are chosen such that the determinant of the $4\times4$
matrix with the blocks $V$ and $W$ is \<open>bilin (wedge V) (wedge W)\<close>.\<close>

lemma exhaust_6: "x = 1 \<or> x = 2 \<or> x = 3 \<or> x = 4 \<or> x = 5 \<or> x = 6" for x :: 6
proof (induct x)
  case (of_int z)
  hence "0 \<le> z" "z < 6" by simp_all
  hence "z = 0 \<or> z = 1 \<or> z = 2 \<or> z = 3 \<or> z = 4 \<or> z = 5" by arith
  thus ?case by auto
qed

lemma sum_6: "(\<Sum>x\<in>(UNIV :: 6 set). f x) = f 1 + f 2 + f 3 + f 4 + f 5 + (f 6 :: 'a::comm_monoid_add)"
proof -
  have U: "(UNIV :: 6 set) = {1, 2, 3, 4, 5, 6}" using exhaust_6 by auto
  show ?thesis unfolding U by (simp add: ac_simps)
qed

definition q2 :: complex where "q2 = of_real (1 / sqrt 2)"

lemma q2: "q2 * q2 = 1 / 2" "cnj q2 = q2" "q2 \<noteq> 0"
  by (simp_all add: q2_def of_real_mult[symmetric] del: of_real_mult)

definition bilin :: "complex ^ 'n \<Rightarrow> complex ^ 'n::finite \<Rightarrow> complex" where "bilin x y = (\<Sum>j\<in>UNIV. x $ j * y $ j)"

definition det2 :: "complex ^ 2 ^ 2 \<Rightarrow> complex" where "det2 M = M $ 1 $ 1 * M $ 2 $ 2 - M $ 1 $ 2 * M $ 2 $ 1"

definition wedge :: "complex ^ 2 ^ 4 \<Rightarrow> complex ^ 6" where
  "wedge V = (\<chi> j. if j = 1 then q2 * (minor2 V 1 2 + minor2 V 3 4) else if j = 2 then - \<i> * q2 * (minor2 V 1 2 - minor2 V 3 4)
     else if j = 3 then q2 * (minor2 V 1 3 - minor2 V 2 4) else if j = 4 then - \<i> * q2 * (minor2 V 1 3 + minor2 V 2 4)
     else if j = 5 then q2 * (minor2 V 1 4 + minor2 V 2 3) else - \<i> * q2 * (minor2 V 1 4 - minor2 V 2 3))"

lemma wedge_entries:
  "wedge V $ 1 = q2 * (minor2 V 1 2 + minor2 V 3 4)" "wedge V $ 2 = - \<i> * q2 * (minor2 V 1 2 - minor2 V 3 4)"
  "wedge V $ 3 = q2 * (minor2 V 1 3 - minor2 V 2 4)" "wedge V $ 4 = - \<i> * q2 * (minor2 V 1 3 + minor2 V 2 4)"
  "wedge V $ 5 = q2 * (minor2 V 1 4 + minor2 V 2 3)" "wedge V $ 6 = - \<i> * q2 * (minor2 V 1 4 - minor2 V 2 3)"
  by (simp_all add: wedge_def)

lemma cinner_wedge: "cinner (wedge V) (wedge W) = det2 (adj V ** W)"
proof -
  have p: "cnj (q2 * a) * (q2 * b) = 1 / 2 * (cnj a * b)" "cnj (- \<i> * q2 * a) * (- \<i> * q2 * b) = 1 / 2 * (cnj a * b)" for a b
  proof -
    have "cnj (q2 * a) * (q2 * b) = (q2 * q2) * (cnj a * b)" "cnj (- \<i> * q2 * a) * (- \<i> * q2 * b) = (- \<i> * \<i>) * ((q2 * q2) * (cnj a * b))"
      unfolding complex_cnj_mult complex_cnj_minus complex_cnj_i q2(2) by (simp_all only: mult_ac minus_minus mult_minus_left mult_minus_right)
    thus "cnj (q2 * a) * (q2 * b) = 1 / 2 * (cnj a * b)" "cnj (- \<i> * q2 * a) * (- \<i> * q2 * b) = 1 / 2 * (cnj a * b)" unfolding q2(1) by simp_all
  qed
  have "cinner (wedge V) (wedge W) = cnj (minor2 V 1 2) * minor2 W 1 2 + cnj (minor2 V 3 4) * minor2 W 3 4 + cnj (minor2 V 1 3) * minor2 W 1 3
      + cnj (minor2 V 2 4) * minor2 W 2 4 + cnj (minor2 V 1 4) * minor2 W 1 4 + cnj (minor2 V 2 3) * minor2 W 2 3"
    unfolding cinner_def sum_6 wedge_entries p complex_cnj_add complex_cnj_diff by (simp add: algebra_simps)
  also have "\<dots> = det2 (adj V ** W)"
    unfolding det2_def matrix_matrix_mult_def adj_def vec_lambda_beta sum_4 minor2_def complex_cnj_add complex_cnj_diff complex_cnj_mult by algebra
  finally show ?thesis .
qed

lemma bilin_wedge: "bilin (wedge V) (wedge W) = minor2 V 1 2 * minor2 W 3 4 + minor2 V 3 4 * minor2 W 1 2 - minor2 V 1 3 * minor2 W 2 4
    - minor2 V 2 4 * minor2 W 1 3 + minor2 V 1 4 * minor2 W 2 3 + minor2 V 2 3 * minor2 W 1 4"
proof -
  have p: "q2 * a * (q2 * b) = 1 / 2 * (a * b)" "- \<i> * q2 * a * (- \<i> * q2 * b) = - 1 / 2 * (a * b)" for a b
  proof -
    have "q2 * a * (q2 * b) = (q2 * q2) * (a * b)" "- \<i> * q2 * a * (- \<i> * q2 * b) = (\<i> * \<i>) * ((q2 * q2) * (a * b))"
      by (simp_all only: mult_ac minus_minus mult_minus_left mult_minus_right)
    thus "q2 * a * (q2 * b) = 1 / 2 * (a * b)" "- \<i> * q2 * a * (- \<i> * q2 * b) = - 1 / 2 * (a * b)" unfolding q2(1) by simp_all
  qed
  show ?thesis unfolding bilin_def sum_6 wedge_entries p by (simp add: algebra_simps)
qed

lemma det_4:
  "Determinants.det (A :: 'a::comm_ring_1 ^ 4 ^ 4) =
     (A $ 1 $ 1 * A $ 2 $ 2 - A $ 1 $ 2 * A $ 2 $ 1) * (A $ 3 $ 3 * A $ 4 $ 4 - A $ 3 $ 4 * A $ 4 $ 3)
   - (A $ 1 $ 1 * A $ 3 $ 2 - A $ 1 $ 2 * A $ 3 $ 1) * (A $ 2 $ 3 * A $ 4 $ 4 - A $ 2 $ 4 * A $ 4 $ 3)
   + (A $ 1 $ 1 * A $ 4 $ 2 - A $ 1 $ 2 * A $ 4 $ 1) * (A $ 2 $ 3 * A $ 3 $ 4 - A $ 2 $ 4 * A $ 3 $ 3)
   + (A $ 2 $ 1 * A $ 3 $ 2 - A $ 2 $ 2 * A $ 3 $ 1) * (A $ 1 $ 3 * A $ 4 $ 4 - A $ 1 $ 4 * A $ 4 $ 3)
   - (A $ 2 $ 1 * A $ 4 $ 2 - A $ 2 $ 2 * A $ 4 $ 1) * (A $ 1 $ 3 * A $ 3 $ 4 - A $ 1 $ 4 * A $ 3 $ 3)
   + (A $ 3 $ 1 * A $ 4 $ 2 - A $ 3 $ 2 * A $ 4 $ 1) * (A $ 1 $ 3 * A $ 2 $ 4 - A $ 1 $ 4 * A $ 2 $ 3)"
proof -
  have f: "finite {2::4, 3, 4}" "1 \<notin> {2::4, 3, 4}" "finite {3::4, 4}" "2 \<notin> {3::4, 4}" "finite {4::4}" "3 \<notin> {4::4}" by auto
  show ?thesis
    unfolding Determinants.det_def UNIV_4
    unfolding sum_over_permutations_insert[OF f(1,2)] sum_over_permutations_insert[OF f(3,4)] sum_over_permutations_insert[OF f(5,6)] permutes_sing
    by (simp add: sign_swap_id permutation_swap_id permutation_compose sign_compose sign_id algebra_simps Transposition.transpose_def)
qed

definition block :: "complex ^ 2 ^ 4 \<Rightarrow> complex ^ 2 ^ 4 \<Rightarrow> complex ^ 4 ^ 4" where
  "block V W = (\<chi> i j. if j = 1 then V $ i $ 1 else if j = 2 then V $ i $ 2 else if j = 3 then W $ i $ 1 else W $ i $ 2)"

lemma det_block: "Determinants.det (block V W) = bilin (wedge V) (wedge W)"
  unfolding det_4 bilin_wedge minor2_def block_def by (simp add: algebra_simps)

lemma bilin_commute: "bilin x y = bilin y x"
  by (simp add: bilin_def mult.commute)

text \<open>The product of two such determinants with a common isometry $V$.\<close>

lemma bilin_products:
  assumes iso: "adj V ** V = mat 1"
  shows "cnj (bilin (wedge V) (wedge W)) * bilin (wedge V) (wedge X)
      = det2 (\<chi> a b. (adj W ** X) $ a $ b - ((adj W ** V) ** (adj V ** X)) $ a $ b)"
proof -
  have ad: "Determinants.det (adj A) = cnj (Determinants.det A)" for A :: "complex ^ 4 ^ 4"
    unfolding det_4 adj_def vec_lambda_beta complex_cnj_add complex_cnj_diff complex_cnj_mult by algebra
  have e: "(adj (block V W) ** block V X) $ p $ q = (\<Sum>i\<in>UNIV. cnj (block V W $ i $ p) * block V X $ i $ q)" for p q
    by (simp add: adj_def matrix_matrix_mult_def)
  have I: "(adj V ** V) $ a $ b = (if a = b then 1 else 0)" for a b unfolding iso by (simp add: mat_def)
  have "cnj (bilin (wedge V) (wedge W)) * bilin (wedge V) (wedge X) = Determinants.det (adj (block V W) ** block V X)"
    unfolding det_mul ad det_block ..
  also have "\<dots> = det2 (\<chi> a b. (adj W ** X) $ a $ b - ((adj W ** V) ** (adj V ** X)) $ a $ b)"
  proof -
    have c: "block V Y $ i $ 1 = V $ i $ 1" "block V Y $ i $ 2 = V $ i $ 2" "block V Y $ i $ 3 = Y $ i $ 1" "block V Y $ i $ 4 = Y $ i $ 2" for Y i
      by (simp_all add: block_def)
    show ?thesis unfolding det_4 e c product_entry[symmetric] I det2_def vec_lambda_beta mult_entry_2 by (simp add: algebra_simps)
  qed
  finally show ?thesis .
qed

text \<open>The sum over a frame.\<close>

lemma plane_frame_minors:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F: "plane_frame V"
  shows "(\<Sum>k\<in>UNIV. minor2 (V k) a b * cnj (minor2 (V k) p q)) = 8 / 3 * ((if a = p \<and> b = q then 1 else 0) - (if a = q \<and> b = p then 1 else 0))"
proof -
  let ?R = "(if a = p \<and> b = q then 1 else 0) - (if a = q \<and> b = p then 1 else 0) :: complex"
  have "(\<Sum>k\<in>UNIV. minor2 (V k) a b * cnj (minor2 (V k) p q))
      = (\<Sum>k\<in>UNIV. V k $ a $ 1 * V k $ b $ 2 * cnj (minor2 (V k) p q)) - (\<Sum>k\<in>UNIV. V k $ a $ 2 * V k $ b $ 1 * cnj (minor2 (V k) p q))"
    unfolding sum_subtractf[symmetric] minor2_def[of _ a b] by (rule sum.cong[OF refl]) (simp only: left_diff_distrib)
  also have "\<dots> = 4 / 3 * ?R + 4 / 3 * ?R"
    unfolding plane_frameD(3)[OF F] by (simp add: sgn2_def)
  finally show ?thesis by simp
qed

lemma plane_frame_wedge:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F: "plane_frame V"
  shows "(\<Sum>k\<in>UNIV. wedge (V k) $ a * cnj (wedge (V k) $ b)) = (if a = b then 8 / 3 else 0)"
proof -
  note M = plane_frame_minors[OF F]
  have l: "(\<Sum>k\<in>UNIV. (c * (x k + \<alpha> * y k)) * cnj (c' * (x' k + \<beta> * y' k)))
      = c * cnj c' * ((\<Sum>k\<in>UNIV. x k * cnj (x' k)) + cnj \<beta> * (\<Sum>k\<in>UNIV. x k * cnj (y' k)) + \<alpha> * (\<Sum>k\<in>UNIV. y k * cnj (x' k)) + \<alpha> * cnj \<beta> * (\<Sum>k\<in>UNIV. y k * cnj (y' k)))"
    for c c' \<alpha> \<beta> and x x' y y' :: "'k \<Rightarrow> complex"
    unfolding sum_distrib_left sum.distrib[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps)
  have e: "wedge W $ 1 = q2 * (minor2 W 1 2 + 1 * minor2 W 3 4)" "wedge W $ 2 = (- \<i> * q2) * (minor2 W 1 2 + (- 1) * minor2 W 3 4)"
    "wedge W $ 3 = q2 * (minor2 W 1 3 + (- 1) * minor2 W 2 4)" "wedge W $ 4 = (- \<i> * q2) * (minor2 W 1 3 + 1 * minor2 W 2 4)"
    "wedge W $ 5 = q2 * (minor2 W 1 4 + 1 * minor2 W 2 3)" "wedge W $ 6 = (- \<i> * q2) * (minor2 W 1 4 + (- 1) * minor2 W 2 3)" for W
    by (simp_all add: wedge_entries)
  have q: "q2 * (q2 * z) = z / 2" for z using q2(1) by (simp add: mult.assoc[symmetric])
  show ?thesis
    using exhaust_6[of a] exhaust_6[of b]
    by (elim disjE) (simp_all only: e l M, simp_all add: q2(1,2) q)
qed

end
