theory Planes_Do_Not_Meet
  imports Twelve_Planes
begin

section \<open>No two planes meet\<close>

lemma cauchy_schwarz:
  assumes x: "cinner x x = of_real a" and y: "cinner y y = of_real c"
  shows "(cmod (cinner x y))\<^sup>2 \<le> a * c"
proof (cases "y = 0")
  case True
  have "cinner x y = 0" "cinner y y = 0" unfolding True by (simp_all add: cinner_def)
  thus ?thesis using y by simp
next
  case False
  have nn: "\<exists>r \<ge> 0. cinner z z = of_real r" for z :: "complex ^ 'a"
  proof -
    have "cinner z z = of_real (\<Sum>i\<in>UNIV. (cmod (z $ i))\<^sup>2)"
      unfolding cinner_def of_real_sum by (rule sum.cong[OF refl]) (simp only: complex_norm_square mult.commute)
    moreover have "0 \<le> (\<Sum>i\<in>UNIV. (cmod (z $ i))\<^sup>2)" by (intro sum_nonneg) simp
    ultimately show ?thesis by blast
  qed
  have c0: "c > 0" using nn[of y] False cinner_self_zero[of y] unfolding y of_real_eq_iff by (auto simp: order.strict_iff_order)
  let ?z = "of_real c *s x - cinner y x *s y"
  have "cinner ?z ?z = of_real c * (of_real c * of_real a - cinner x y * cinner y x)"
    unfolding cinner_diff_left cinner_diff_right cinner_scale_left cinner_scale_right x y complex_cnj_complex_of_real cinner_commute[of y x, symmetric]
    unfolding cinner_commute[of x y, symmetric] by algebra
  also have "\<dots> = of_real (c * (c * a - (cmod (cinner x y))\<^sup>2))"
    unfolding cinner_commute[of y x] complex_norm_square[symmetric] by simp
  finally obtain r where "0 \<le> r" "complex_of_real (c * (c * a - (cmod (cinner x y))\<^sup>2)) = of_real r" using nn[of ?z] by auto
  hence "0 \<le> c * (c * a - (cmod (cinner x y))\<^sup>2)" unfolding of_real_eq_iff by simp
  thus ?thesis using c0 by (simp add: zero_le_mult_iff mult.commute)
qed

lemma abs_s_le_one:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes D: "plane_data V e s n" and iso: "\<And>k. adj (V k) ** V k = mat 1" and jk: "j \<noteq> k"
  shows "\<bar>s j k\<bar> \<le> 1"
proof -
  let ?s = "s j k" and ?n = "n j k" and ?Z = "pauli_mat (s j k) (n j k)"
  have I: "cinner (col (V l) a) (col (V l) b) = (if a = b then 1 else 0)" for l a b unfolding cinner_col iso by (simp add: mat_def)
  have ee: "cnj (e j k) * e j k = 1" using phase_square[OF D jk] by (simp add: mult.commute)
  note G = plane_dataD(6)[OF D jk, folded cinner_col]
  have G': "cinner (col (V k) b) (col (V j) a) = cnj (e j k) * ?Z $ b $ a" for a b
    unfolding cinner_commute[of "col (V k) b"] G complex_cnj_mult pauli_mat_cnj ..
  define w where "w a = col (V k) a - (cinner (col (V j) 1) (col (V k) a) *s col (V j) 1 + cinner (col (V j) 2) (col (V k) a) *s col (V j) 2)" for a
  have W: "cinner (w a) (w b) = (if a = b then 1 else 0) - (?Z $ a $ 1 * ?Z $ 1 $ b + ?Z $ a $ 2 * ?Z $ 2 $ b)" for a b
  proof -
    have "cinner (w a) (w b) = (if a = b then 1 else 0) - (cnj (e j k) * e j k) * (?Z $ a $ 1 * ?Z $ 1 $ b + ?Z $ a $ 2 * ?Z $ 2 $ b)"
      unfolding w_def cinner_diff_left cinner_diff_right cinner_add_left cinner_add_right cinner_scale_left cinner_scale_right I G G' complex_cnj_mult pauli_mat_cnj
      by (simp add: algebra_simps)
    thus ?thesis unfolding ee by simp
  qed
  have nn: "(?n $ 1)\<^sup>2 + (?n $ 2)\<^sup>2 + (?n $ 3)\<^sup>2 = 1 / 3 + ?s\<^sup>2 / 9"
    using plane_dataD(5)[OF D jk] by (simp add: inner_vec_def sum_3 power2_eq_square)
  define q where "q = (?n $ 1)\<^sup>2 + (?n $ 2)\<^sup>2"
  have 1: "cinner (w 1) (w 1) = of_real (1 - (?s / 3 + ?n $ 3)\<^sup>2 - q)" and 2: "cinner (w 2) (w 2) = of_real (1 - (?s / 3 - ?n $ 3)\<^sup>2 - q)"
    and 3: "cinner (w 1) (w 2) = - (of_real (2 / 3 * ?s) * ?Z $ 1 $ 2)"
    unfolding W pauli_mat_entries q_def by (simp_all add: complex_eq_iff power2_eq_square algebra_simps)
  have "(cmod (?Z $ 1 $ 2))\<^sup>2 = q" unfolding pauli_mat_entries q_def cmod_power2 by simp
  hence "(cmod (cinner (w 1) (w 2)))\<^sup>2 = (2 / 3 * ?s)\<^sup>2 * q" unfolding 3 norm_minus_cancel norm_mult power_mult_distrib norm_of_real power2_abs by simp
  hence "(2 / 3 * ?s)\<^sup>2 * q \<le> (1 - (?s / 3 + ?n $ 3)\<^sup>2 - q) * (1 - (?s / 3 - ?n $ 3)\<^sup>2 - q)" using cauchy_schwarz[OF 1 2] by simp
  hence "0 \<le> (1 - (?s / 3 + ?n $ 3)\<^sup>2 - q) * (1 - (?s / 3 - ?n $ 3)\<^sup>2 - q) - (2 / 3 * ?s)\<^sup>2 * q" by (simp only: diff_ge_0_iff_ge)
  also have "(1 - (?s / 3 + ?n $ 3)\<^sup>2 - q) * (1 - (?s / 3 - ?n $ 3)\<^sup>2 - q) - (2 / 3 * ?s)\<^sup>2 * q
      = (1 - ?s\<^sup>2 / 9 - (q + (?n $ 3)\<^sup>2))\<^sup>2 - (2 / 3 * ?s)\<^sup>2 * (q + (?n $ 3)\<^sup>2)"
    by (simp add: power2_eq_square algebra_simps)
  also have "\<dots> = 4 / 9 * (1 - ?s\<^sup>2)" unfolding q_def nn by (simp add: power2_eq_square algebra_simps)
  finally have "?s\<^sup>2 \<le> 1" by simp
  thus ?thesis by (simp add: abs_square_le_1)
qed

lemma trace_condition_vectors:
  assumes T: "trace_condition t s n" and nu: "(nu 4 t)\<^sup>2 \<le> 1"
  shows "\<exists>\<xi> \<eta> :: complex ^ 2. norm \<xi> = 1 \<and> norm \<eta> = 1 \<and> vector_condition (tau 4 t) \<xi> \<eta> s n \<and> (cmod (cinner \<xi> \<eta>))\<^sup>2 = (nu 4 t)\<^sup>2"
proof (intro exI conjI)
  define c where "c = nu 4 t"
  define r where "r = sqrt (1 - c\<^sup>2)"
  have r2: "r\<^sup>2 = 1 - c\<^sup>2" unfolding r_def using nu by (simp add: c_def)
  let ?\<xi> = "vector [1, 0] :: complex ^ 2" and ?\<eta> = "vector [of_real c, of_real r] :: complex ^ 2"
  have nm: "norm x = 1" if "(cmod (x $ 1))\<^sup>2 + (cmod (x $ 2))\<^sup>2 = 1" for x :: "complex ^ 2"
    using that unfolding norm_vec_def L2_set_def by (simp add: sum_2)
  show "norm ?\<xi> = 1" by (rule nm) simp
  show "norm ?\<eta> = 1" by (rule nm) (simp add: r2)
  show "(cmod (cinner ?\<xi> ?\<eta>))\<^sup>2 = (nu 4 t)\<^sup>2" unfolding cinner_def sum_2 by (simp add: c_def)
  show "vector_condition (tau 4 t) ?\<xi> ?\<eta> s n"
    unfolding vector_condition_def
  proof (intro allI impI)
    fix j k :: 'a assume jk: "j \<noteq> k"
    let ?Z = "pauli_mat (s j k) (n j k)"
    have e: "?Z $ 1 $ 1 = of_real (s j k / 3 + n j k $ 3)" "?Z $ 1 $ 2 = cnj (Complex (n j k $ 1) (n j k $ 2))"
      "?Z $ 2 $ 1 = Complex (n j k $ 1) (n j k $ 2)" "?Z $ 2 $ 2 = of_real (s j k / 3 - n j k $ 3)"
      unfolding pauli_mat_entries by (simp_all add: complex_eq_iff)
    have 1: "quad_form ?Z ?\<xi> = of_real (s j k / 3 + n j k $ 3)" unfolding quad_form_entries[OF e] by simp
    have "quad_form ?Z ?\<eta> = of_real ((s j k / 3 + n j k $ 3) * c\<^sup>2 + (s j k / 3 - n j k $ 3) * r\<^sup>2 + 2 * (n j k $ 1 * c * r))"
      unfolding quad_form_entries[OF e] by simp
    also have "(s j k / 3 + n j k $ 3) * c\<^sup>2 + (s j k / 3 - n j k $ 3) * r\<^sup>2 + 2 * (n j k $ 1 * c * r) = s j k / 3 + 2 * c * r * n j k $ 1 + (2 * c\<^sup>2 - 1) * n j k $ 3"
      unfolding r2 by (simp add: algebra_simps diff_divide_distrib)
    finally have 2: "quad_form ?Z ?\<eta> = of_real (s j k / 3 + 2 * c * r * n j k $ 1 + (2 * c\<^sup>2 - 1) * n j k $ 3)" .
    show "quad_form ?Z ?\<xi> * quad_form ?Z ?\<eta> = of_real (tau 4 t)"
      unfolding 1 2 of_real_mult[symmetric] of_real_eq_iff using T[unfolded trace_condition_def, rule_format, OF jk] unfolding c_def[symmetric] r_def[symmetric] .
  qed
qed

theorem planes_do_not_meet:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and T: "trace_condition t s n"
    and d: "CARD('d) = 4" and k: "CARD('k) = 16" and t: "t \<noteq> 0" "t < 1" "- 1 \<le> 4 * t" and ij: "i \<noteq> j"
  shows "\<bar>s i j\<bar> < 1"
proof (rule ccontr)
  assume "\<not> \<bar>s i j\<bar> < 1"
  hence s1: "\<bar>s i j\<bar> = 1" using abs_s_le_one[OF D plane_frameD(1)[OF F] ij] by simp
  have "(nu 4 t)\<^sup>2 \<le> 1" using nu_bounds(3)[of 4 t] t by simp
  then obtain \<xi> \<eta> :: "complex ^ 2" where nx: "norm \<xi> = 1" and ny: "norm \<eta> = 1" and VC: "vector_condition (tau 4 t) \<xi> \<eta> s n"
    using trace_condition_vectors[OF T] by blast
  have t0: "tau 4 t \<noteq> 0" unfolding tau_def using t by simp
  obtain W :: "'k \<Rightarrow> complex ^ 2 ^ 'd" and e' s' n' \<xi>' \<eta>' where "plane_frame W" "plane_data W e' s' n'" and V: "vector_condition (tau 4 t) \<xi>' \<eta>' s' n'"
    and n: "norm \<xi>' = 1" "norm \<eta>' = 1" and "s' i j = 1" "n' i j = vector [0, 0, 2 / 3]" "\<forall>l. l \<noteq> i \<longrightarrow> e' i l = 1"
    using meeting_normal_form[OF F D VC nx ny ij s1] by blast
  hence "meeting_planes W e' s' n' i j" unfolding meeting_planes_def using d k ij by blast
  thus False using planes_do_not_meet_normal_form[OF _ V t0 n] by blast
qed

end
