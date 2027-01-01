theory Traceless_Frames
  imports Entanglement_Breaking Hermitian_Expansion
begin

section \<open>Parseval frames of the traceless matrices\<close>

text \<open>A list of rank-one matrices is a Kraus list of $\Phi_{-1/d}$ if and only if its members have trace zero and form
a Parseval frame of the space of traceless matrices.\<close>

lemma kraus_from_entries:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  assumes e: "\<And>i j k l. (\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real t * (if i = j \<and> k = l then 1 else 0)"
  shows "depolarizing_map t X = (\<Sum>R\<leftarrow>Rs. R ** X ** adj R)"
proof -
  have s: "(\<Sum>R\<leftarrow>Ss. R ** X ** adj R) $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. X $ j $ l * (\<Sum>R\<leftarrow>Ss. R $ i $ j * cnj (R $ k $ l)))" for Ss :: "(complex ^ 'd ^ 'd) list" and i k
  proof (induction Ss)
    case (Cons R Ss)
    have "(R ** X ** adj R) $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. X $ j $ l * (R $ i $ j * cnj (R $ k $ l)))"
      unfolding matrix_matrix_mult_def adj_def vec_lambda_beta sum_distrib_right by (intro sum.cong refl) (simp only: mult_ac)
    thus ?case using Cons by (simp add: distrib_left sum.distrib)
  qed simp
  have "(\<Sum>R\<leftarrow>Rs. R ** X ** adj R) $ i $ k = depolarizing_map t X $ i $ k" for i k
  proof -
    have "(\<Sum>R\<leftarrow>Rs. R ** X ** adj R) $ i $ k = (\<Sum>l\<in>UNIV. \<Sum>j\<in>UNIV. (if j = l then (if i = k then X $ j $ l else 0) else 0) + (if i = j then (if k = l then of_real t * X $ j $ l else 0) else 0))"
      unfolding s e by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = (if i = k then trace X else 0) + of_real t * X $ i $ k" unfolding sum.distrib by (simp add: trace_def)
    finally show ?thesis by (simp add: depolarizing_map_def mat_def scaleR_conv_of_real[of _ "_ :: complex"])
  qed
  thus ?thesis by (simp add: vec_eq_iff)
qed

definition frame_form :: "(complex ^ 'd ^ 'd) list \<Rightarrow> complex ^ 'd::finite ^ 'd \<Rightarrow> complex ^ 'd ^ 'd \<Rightarrow> complex" where
  "frame_form Rs A B = (\<Sum>R\<leftarrow>Rs. hs A R * hs R B)"

definition traceless_parseval_frame :: "(complex ^ 'd::finite ^ 'd) list \<Rightarrow> bool" where
  "traceless_parseval_frame Rs \<longleftrightarrow> (\<forall>R\<in>set Rs. trace R = 0) \<and> (\<forall>A. trace A = 0 \<longrightarrow> (\<Sum>R\<leftarrow>Rs. (cmod (hs R A))\<^sup>2) = Re (hs A A))"

lemma hs_add_right: "hs A (B + C) = hs A B + hs A C"
  by (simp add: hs_def distrib_left sum.distrib)

lemma hs_scale_right: "hs A (\<chi> i j. c * B $ i $ j) = c * hs A B"
  by (simp add: hs_def sum_distrib_left mult_ac)

lemma hs_add_left: "hs (A + B) C = hs A C + hs B C"
  by (simp add: hs_def distrib_right sum.distrib)

lemma frame_form_add_left: "frame_form Rs (A + B) C = frame_form Rs A C + frame_form Rs B C"
  and frame_form_add_right: "frame_form Rs C (A + B) = frame_form Rs C A + frame_form Rs C B"
  and frame_form_scale_left: "frame_form Rs (\<chi> i j. c * A $ i $ j) B = cnj c * frame_form Rs A B"
  and frame_form_scale_right: "frame_form Rs A (\<chi> i j. c * B $ i $ j) = c * frame_form Rs A B"
  unfolding frame_form_def by (induction Rs) (simp_all add: hs_add_left hs_add_right hs_scale_left hs_scale_right algebra_simps)

lemma frame_form_diag: "frame_form Rs A A = of_real (\<Sum>R\<leftarrow>Rs. (cmod (hs R A))\<^sup>2)"
proof -
  have "hs A R * hs R A = of_real ((cmod (hs R A))\<^sup>2)" for R
    unfolding complex_norm_square hs_commute[of R A, symmetric] by (subst hs_commute[of A R]) (simp add: mult.commute)
  thus ?thesis unfolding frame_form_def by (induction Rs) simp_all
qed

lemma hs_diag_real: "hs A A = of_real (Re (hs A A))"
  using hs_commute[of A A] by (simp add: complex_eq_iff)

text \<open>Polarisation.\<close>

lemma frame_form_traceless:
  assumes F: "traceless_parseval_frame Rs" and A: "trace A = 0" and B: "trace B = 0"
  shows "frame_form Rs A B = hs A B"
proof -
  define q where "q A B = frame_form Rs A B - hs A B" for A B
  have z: "q C C = 0" if "trace C = 0" for C
    unfolding q_def frame_form_diag using F that hs_diag_real[of C] by (simp add: traceless_parseval_frame_def)
  let ?iB = "\<chi> i j. \<i> * B $ i $ j"
  have iB: "trace ?iB = 0" using B by (simp add: trace_def sum_distrib_left[symmetric])
  have add: "trace (A + C) = trace A + trace C" for A C :: "complex ^ 'a ^ 'a" by (simp add: trace_def sum.distrib)
  have "q (A + B) (A + B) = 0" "q (A + ?iB) (A + ?iB) = 0" using A B iB by (simp_all add: z add)
  moreover have "q (A + C) (A + C) = q A A + q A C + q C A + q C C" for C
    unfolding q_def frame_form_add_left frame_form_add_right hs_add_left hs_add_right by simp
  moreover have "q A ?iB = \<i> * q A B" "q ?iB A = - \<i> * q B A"
    unfolding q_def frame_form_scale_left frame_form_scale_right hs_scale_left hs_scale_right by (simp_all add: algebra_simps)
  ultimately have "q A B + q B A = 0" "\<i> * q A B - \<i> * q B A = 0" using z[OF A] z[OF B] z[OF iB] by simp_all
  hence "q A B = 0" by (simp add: complex_eq_iff)
  thus ?thesis by (simp add: q_def)
qed

lemma hs_unit: "hs (outer (axis i 1) (axis j 1)) A = A $ i $ j"
proof -
  have "cnj (outer (axis i 1) (axis j 1) $ a $ b) * A $ a $ b = (if b = j then (if a = i then A $ a $ b else 0) else 0)" for a b
    by (simp add: outer_def axis_def)
  thus ?thesis unfolding hs_def by simp
qed

lemma frame_form_entries: "frame_form Rs (outer (axis i 1) (axis j 1)) (outer (axis k 1) (axis l 1)) = (\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ k $ l))"
proof -
  have "hs R (outer (axis k 1) (axis l 1)) = cnj (R $ k $ l)" for R by (subst hs_commute) (simp only: hs_unit)
  thus ?thesis unfolding frame_form_def hs_unit by simp
qed

lemma frame_form_expand: "frame_form Rs A B = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. cnj (A $ i $ j) * B $ k $ l * (\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ k $ l)))"
proof (induction Rs)
  case (Cons R Rs)
  have "hs A R * hs R B = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. cnj (A $ i $ j) * B $ k $ l * (R $ i $ j * cnj (R $ k $ l)))"
  proof -
    have "hs A R * hs R B = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. cnj (A $ i $ j) * R $ i $ j * hs R B)" unfolding hs_def[of A R] sum_distrib_right ..
    also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. cnj (A $ i $ j) * B $ k $ l * (R $ i $ j * cnj (R $ k $ l)))"
      unfolding hs_def sum_distrib_left by (intro sum.cong refl) (simp only: mult_ac)
    finally show ?thesis .
  qed
  thus ?case using Cons by (simp add: frame_form_def distrib_left sum.distrib)
qed (simp add: frame_form_def)

theorem kraus_list_iff_parseval_frame:
  fixes Rs :: "(complex ^ 'd::finite ^ 'd) list"
  shows "rank_one_kraus (depolarizing_map (- 1 / real CARD('d))) Rs \<longleftrightarrow> (\<forall>R\<in>set Rs. \<exists>x y. R = outer x y) \<and> traceless_parseval_frame Rs"
proof (intro iffI conjI)
  let ?D = "real CARD('d)" and ?t = "- 1 / real CARD('d)"
  assume K: "rank_one_kraus (depolarizing_map ?t) Rs"
  show "\<forall>R\<in>set Rs. \<exists>x y. R = outer x y" using K by (simp add: rank_one_kraus_def)
  note E = rank_one_kraus_entries[OF K]
  have F: "frame_form Rs A B = hs A B + of_real ?t * (cnj (trace A) * trace B)" for A B
  proof -
    have "frame_form Rs A B = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. (if i = k then (if j = l then cnj (A $ i $ j) * B $ k $ l else 0) else 0) + (if l = k then (if i = j then of_real ?t * cnj (A $ i $ j) * B $ k $ l else 0) else 0))"
      unfolding frame_form_expand E by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = hs A B + (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then of_real ?t * cnj (A $ i $ j) * trace B else 0)"
      unfolding sum.distrib
    proof (rule arg_cong2[of _ _ _ _ "(+)"])
      show "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. if i = k then (if j = l then cnj (A $ i $ j) * B $ k $ l else 0) else 0) = hs A B"
        unfolding hs_def
      proof (intro sum.cong refl)
        fix i j
        have "(\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. if i = k then (if j = l then cnj (A $ i $ j) * B $ k $ l else 0) else 0) = (\<Sum>k\<in>UNIV. if i = k then (\<Sum>l\<in>UNIV. if j = l then cnj (A $ i $ j) * B $ k $ l else 0) else 0)"
          by (intro sum.cong refl) simp
        thus "(\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. if i = k then (if j = l then cnj (A $ i $ j) * B $ k $ l else 0) else 0) = cnj (A $ i $ j) * B $ i $ j" by simp
      qed
      show "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. if l = k then (if i = j then of_real ?t * cnj (A $ i $ j) * B $ k $ l else 0) else 0)
          = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then of_real ?t * cnj (A $ i $ j) * trace B else 0)"
        by (intro sum.cong refl) (simp add: trace_def sum_distrib_left)
    qed
    also have "\<dots> = hs A B + of_real ?t * (cnj (trace A) * trace B)" 
    proof -
      have "(\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. if i = j then of_real ?t * cnj (A $ i $ j) * trace B else 0) = (\<Sum>i\<in>UNIV. of_real ?t * (cnj (A $ i $ i) * trace B))"
        by (simp add: mult.assoc)
      also have "\<dots> = of_real ?t * (cnj (trace A) * trace B)" unfolding trace_def[of A] cnj_sum sum_distrib_right sum_distrib_left ..
      finally show ?thesis by simp
    qed
    finally show ?thesis .
  qed
  show "traceless_parseval_frame Rs"
    unfolding traceless_parseval_frame_def
  proof (intro conjI ballI allI impI)
    have I: "hs (mat 1) (mat 1 :: complex ^ 'd ^ 'd) = of_real ?D" "trace (mat 1 :: complex ^ 'd ^ 'd) = of_real ?D" by (simp_all add: hs_one) (simp_all add: trace_def mat_def)
    have "complex_of_real (\<Sum>R\<leftarrow>Rs. (cmod (hs R (mat 1)))\<^sup>2) = 0"
      unfolding frame_form_diag[symmetric] F I by simp
    hence "(\<Sum>R\<leftarrow>Rs. (cmod (hs R (mat 1)))\<^sup>2) = 0" by (simp only: of_real_eq_0_iff)
    hence z: "\<forall>v\<in>set (map (\<lambda>R. (cmod (hs R (mat 1)))\<^sup>2) Rs). v = 0" by (subst (asm) sum_list_nonneg_eq_0_iff) auto
    fix R assume "R \<in> set Rs"
    hence "hs R (mat 1) = 0" using z by simp
    hence "hs (mat 1) R = 0" using hs_commute[of "mat 1" R] by simp
    thus "trace R = 0" by (simp only: hs_one)
  next
    fix A :: "complex ^ 'd ^ 'd" assume "trace A = 0"
    hence "complex_of_real (\<Sum>R\<leftarrow>Rs. (cmod (hs R A))\<^sup>2) = hs A A" unfolding frame_form_diag[symmetric] F by simp
    thus "(\<Sum>R\<leftarrow>Rs. (cmod (hs R A))\<^sup>2) = Re (hs A A)" by (metis Re_complex_of_real)
  qed
next
  let ?D = "real CARD('d)" and ?t = "- 1 / real CARD('d)"
  assume A: "(\<forall>R\<in>set Rs. \<exists>x y. R = outer x y) \<and> traceless_parseval_frame Rs"
  hence F: "traceless_parseval_frame Rs" by blast
  have tr0: "hs (mat c) R = 0" "hs R (mat c) = 0" if "R \<in> set Rs" for R c
  proof -
    have "trace R = 0" using F that by (simp add: traceless_parseval_frame_def)
    moreover have m: "hs (mat c) R = cnj c * trace R" for c R
    proof -
      have "cnj (mat c $ i $ j) * R $ i $ j = (if i = j then cnj c * R $ i $ j else 0)" for i j by (simp add: mat_def)
      thus ?thesis by (simp add: hs_def trace_def sum_distrib_left)
    qed
    ultimately show z: "hs (mat c) R = 0" by (simp only: m mult_zero_right)
    thus "hs R (mat c) = 0" using hs_commute[of R "mat c"] by simp
  qed
  have tl: "frame_form Rs (A - mat a) (B - mat b) = frame_form Rs A B" for A B a b
  proof -
    have "hs (A - mat a) R * hs R (B - mat b) = hs A R * hs R B" if "R \<in> set Rs" for R
    proof -
      have "hs A R = hs (A - mat a) R + hs (mat a) R" "hs R B = hs R (B - mat b) + hs R (mat b)"
        unfolding hs_add_left[symmetric] hs_add_right[symmetric] by simp_all
      thus ?thesis unfolding tr0[OF that] by simp
    qed
    thus ?thesis unfolding frame_form_def by (intro arg_cong[of _ _ sum_list] map_cong refl)
  qed
  have "(\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ k $ l)) = (if i = k \<and> j = l then 1 else 0) + of_real ?t * (if i = j \<and> k = l then 1 else 0)" for i j k l
  proof -
    let ?E = "\<lambda>i j. outer (axis i 1) (axis j 1) :: complex ^ 'd ^ 'd"
    have trE: "trace (?E i j) = (if i = j then 1 else 0)" for i j
      unfolding trace_def outer_def axis_def by (simp add: if_distrib[of "\<lambda>x. x * _"] cong: if_cong)
    define a b where "a = trace (?E i j) / of_nat CARD('d)" and "b = trace (?E k l) / of_nat CARD('d)"
    have t0: "trace (A - mat (trace A / of_nat CARD('d))) = 0" for A :: "complex ^ 'd ^ 'd" by (simp add: trace_def mat_def sum_subtractf)
    have "(\<Sum>R\<leftarrow>Rs. R $ i $ j * cnj (R $ k $ l)) = frame_form Rs (?E i j - mat a) (?E k l - mat b)"
      unfolding tl frame_form_entries ..
    also have "\<dots> = hs (?E i j - mat a) (?E k l - mat b)" by (rule frame_form_traceless[OF F]) (simp_all only: a_def b_def t0)
    also have "\<dots> = (if i = k \<and> j = l then 1 else 0) + of_real ?t * (if i = j \<and> k = l then 1 else 0)"
    proof -
      have tB: "trace (?E k l - mat b) = 0" unfolding b_def by (rule t0)
      have "hs (?E i j - mat a) (?E k l - mat b) + hs (mat a) (?E k l - mat b) = hs (?E i j) (?E k l - mat b)"
        unfolding hs_add_left[symmetric] by simp
      moreover have "hs (mat a) C = cnj a * trace C" for C :: "complex ^ 'd ^ 'd"
      proof -
        have "cnj (mat a $ p $ q) * C $ p $ q = (if p = q then cnj a * C $ p $ q else 0)" for p q by (simp add: mat_def)
        thus ?thesis by (simp add: hs_def trace_def sum_distrib_left)
      qed
      note m = this
      have "hs (mat a) (?E k l - mat b) = 0" using m[of "?E k l - mat b"] tB by (simp only: mult_zero_right)
      ultimately have "hs (?E i j - mat a) (?E k l - mat b) = (?E k l - mat b) $ i $ j" unfolding hs_unit by (simp only: add_0_right)
      thus ?thesis unfolding b_def trE by (simp add: outer_def axis_def mat_def)
    qed
    finally show ?thesis .
  qed
  from kraus_from_entries[OF this] A show "rank_one_kraus (depolarizing_map ?t) Rs" unfolding rank_one_kraus_def by blast
qed

end
