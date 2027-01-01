theory Plane_Families
  imports Vanishing_Sums Pauli_Triples
begin

section \<open>The planes of a decomposition\<close>

text \<open>Let $V_k:\mathbb C^2\to\mathbb C^d$ be the isometry with first column $x_k$ and with
$V_k(\nu e_1+\rho e_2)=y_k$, where $\rho=\sqrt{1-\nu^2}$.  The properties (F1)--(F5) of these isometries
are collected in the predicate \<open>plane_family\<close>.  The properties (F4) and (F5) together are one
statement about $\sum_kV_k\otimes V_k\otimes\overline{\Omega_k}$.\<close>

definition plane :: "real \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 'd \<Rightarrow> complex ^ 2 ^ 'd" where
  "plane n u v = (\<chi> i j. if j = 1 then u $ i else (v $ i - of_real n * u $ i) / of_real (sqrt (1 - n\<^sup>2)))"

definition minor2 :: "complex ^ 2 ^ 'd \<Rightarrow> 'd \<Rightarrow> 'd \<Rightarrow> complex" where
  "minor2 V p q = V $ p $ 1 * V $ q $ 2 - V $ p $ 2 * V $ q $ 1"

definition sgn2 :: "2 \<Rightarrow> 2 \<Rightarrow> complex" where
  "sgn2 \<beta> \<beta>' = (if \<beta> = \<beta>' then 0 else if \<beta> = 1 then 1 else - 1)"

definition plane_family :: "real \<Rightarrow> ('k::finite \<Rightarrow> complex ^ 2 ^ 'd::finite) \<Rightarrow> bool" where
  "plane_family t V \<longleftrightarrow>
     (\<forall>k. adj (V k) ** V k = mat 1) \<and>
     (\<forall>j k. j \<noteq> k \<longrightarrow> (\<exists>e s a b c. cmod e = 1 \<and> a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / (real CARD('d) - 1) + s\<^sup>2 \<and>
        (\<forall>\<alpha> \<beta>. (adj (V j) ** V k) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>) \<and>
        (s + c) * (s + 2 * nu CARD('d) t * sqrt (1 - (nu CARD('d) t)\<^sup>2) * a + (2 * (nu CARD('d) t)\<^sup>2 - 1) * c)
          = tau CARD('d) t)) \<and>
     (\<forall>i \<beta> i' \<beta>'. (\<Sum>k\<in>UNIV. V k $ i $ \<beta> * cnj (V k $ i' $ \<beta>')) = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD('d) else 0)) \<and>
     (\<forall>i j \<beta> \<beta>' p q. (\<Sum>k\<in>UNIV. V k $ i $ \<beta> * V k $ j $ \<beta>' * cnj (minor2 (V k) p q))
        = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
          * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0)))"

lemma one_neq_two [simp]: "(1 :: 2) \<noteq> 2" "(2 :: 2) \<noteq> 1"
  by simp_all

lemma plane_entries: "plane n u v $ i $ 1 = u $ i"
  "plane n u v $ i $ 2 = (v $ i - of_real n * u $ i) / of_real (sqrt (1 - n\<^sup>2))"
  by (simp_all add: plane_def)

lemma nu_bounds:
  assumes d: "2 \<le> d" and t1: "t < 1" and tl: "- 1 \<le> t * d" and dt: "d + t > 0"
  shows "(nu d t)\<^sup>2 = (1 + t * d) / (d + t)" and "1 - (nu d t)\<^sup>2 = (d - 1) * (1 - t) / (d + t)" and "1 - (nu d t)\<^sup>2 > 0"
proof -
  show 1: "(nu d t)\<^sup>2 = (1 + t * d) / (d + t)" unfolding nu_def using tl dt by simp
  have "1 - (1 + t * d) / (d + t) = ((d + t) - (1 + t * d)) / (d + t)" using dt by (simp add: diff_divide_distrib)
  also have "(d + t) - (1 + t * d) = (d - 1) * (1 - t)" by algebra
  finally show 2: "1 - (nu d t)\<^sup>2 = (d - 1) * (1 - t) / (d + t)" unfolding 1 .
  show "1 - (nu d t)\<^sup>2 > 0" unfolding 2 using d t1 dt by simp
qed

subsection \<open>Products of two planes\<close>

lemma cinner_plane:
  "(adj (plane n u v) ** plane n u' v') $ 1 $ 1 = cinner u u'"
  "(adj (plane n u v) ** plane n u' v') $ 1 $ 2 = (cinner u v' - of_real n * cinner u u') / of_real (sqrt (1 - n\<^sup>2))"
  "(adj (plane n u v) ** plane n u' v') $ 2 $ 1 = (cinner v u' - of_real n * cinner u u') / of_real (sqrt (1 - n\<^sup>2))"
  "(adj (plane n u v) ** plane n u' v') $ 2 $ 2 = (cinner v v' - of_real n * cinner v u' - of_real n * cinner u v'
      + of_real n * of_real n * cinner u u') / (of_real (sqrt (1 - n\<^sup>2)) * of_real (sqrt (1 - n\<^sup>2)))"
proof -
  let ?r = "complex_of_real (sqrt (1 - n\<^sup>2))"
  have E: "(adj A ** B) $ i $ j = (\<Sum>k\<in>UNIV. cnj (A $ k $ i) * B $ k $ j)" for A B :: "complex ^ 2 ^ 'a" and i j
    by (simp add: adj_def matrix_matrix_mult_def)
  show "(adj (plane n u v) ** plane n u' v') $ 1 $ 1 = cinner u u'"
    unfolding E plane_entries cinner_def ..
  show "(adj (plane n u v) ** plane n u' v') $ 1 $ 2 = (cinner u v' - of_real n * cinner u u') / ?r"
    unfolding E plane_entries cinner_def sum_distrib_left sum_subtractf[symmetric] sum_divide_distrib
    by (intro sum.cong refl) (simp add: right_diff_distrib mult_ac)
  show "(adj (plane n u v) ** plane n u' v') $ 2 $ 1 = (cinner v u' - of_real n * cinner u u') / ?r"
    unfolding E plane_entries cinner_def sum_distrib_left sum_subtractf[symmetric] sum_divide_distrib
    by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac)
  show "(adj (plane n u v) ** plane n u' v') $ 2 $ 2 = (cinner v v' - of_real n * cinner v u' - of_real n * cinner u v'
      + of_real n * of_real n * cinner u u') / (?r * ?r)"
    unfolding E plane_entries cinner_def sum_distrib_left sum_subtractf[symmetric] sum.distrib[symmetric] sum_divide_distrib
    by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac)
qed

lemma forall_2x2: "(\<forall>(\<alpha> :: 2) (\<beta> :: 2). Q \<alpha> \<beta>) \<longleftrightarrow> Q 1 1 \<and> Q 1 2 \<and> Q 2 1 \<and> Q 2 2"
  unfolding forall_2 by blast

lemma plane_product:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)"
    and d: "CARD('d) \<ge> 2" and dt: "real CARD('d) + t > 0" and t2: "t\<^sup>2 \<noteq> 1" and jk: "j \<noteq> k"
  defines "n \<equiv> nu (real CARD('d)) t"
  shows "\<exists>e s a b c. cmod e = 1 \<and> a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / (real CARD('d) - 1) + s\<^sup>2 \<and>
      (\<forall>\<alpha> \<beta>. (adj (plane n (x j) (y j)) ** plane n (x k) (y k)) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>) \<and>
      (s + c) * (s + 2 * n * sqrt (1 - n\<^sup>2) * a + (2 * n\<^sup>2 - 1) * c) = tau (real CARD('d)) t"
proof -
  let ?d = "real CARD('d)" and ?\<tau> = "tau (real CARD('d)) t"
  have d2: "2 \<le> ?d" using d by simp
  note nb = nu_bounds[OF d2 t1 tl dt, folded n_def]
  define r where "r = sqrt (1 - n\<^sup>2)"
  have r0: "r > 0" and r2: "r * r = 1 - n\<^sup>2" using nb(3) by (simp_all add: r_def)
  define xx yy xy yx where "xx = cinner (x j) (x k)" and "yy = cinner (y j) (y k)"
    and "xy = cinner (x j) (y k)" and "yx = cinner (y j) (x k)"
  have \<tau>0: "?\<tau> \<noteq> 0" using t0 dt by (simp add: tau_def)
  have ab: "xx * cnj yy = of_real ?\<tau>"
    using normal_decompositionD(4)[OF N jk] unfolding xx_def yy_def cinner_commute[of "y k" "y j"] .
  hence xx0: "xx \<noteq> 0" using \<tau>0 by auto
  define A where "A = cmod xx"
  define e where "e = xx / of_real A"
  have A0: "A > 0" using xx0 by (simp add: A_def)
  have e1: "cmod e = 1" using A0 by (simp add: e_def A_def norm_divide)
  have ee: "e * cnj e = 1" using e1 by (simp only: complex_norm_square[symmetric]) simp
  have xxe: "xx = e * of_real A" using A0 by (simp add: e_def)
  have yye: "yy = e * of_real (?\<tau> / A)"
  proof -
    have "of_real A * (e * cnj yy) = of_real ?\<tau>" using ab unfolding xxe by (simp add: mult_ac)
    hence "e * cnj yy = of_real (?\<tau> / A)" using A0 by (simp add: field_simps)
    hence "cnj (e * cnj yy) = of_real (?\<tau> / A)" by simp
    hence "e * cnj e * yy = e * of_real (?\<tau> / A)" by (simp add: mult_ac)
    thus ?thesis unfolding ee by simp
  qed
  define C where "C = cnj e * yx"
  have yxe: "yx = e * C" using ee unfolding C_def by (simp add: mult.assoc[symmetric])
  have C2: "C * cnj C = of_real (1 / (?d + t))"
  proof -
    have "C * cnj C = of_real ((cmod C)\<^sup>2)" by (simp only: complex_norm_square)
    also have "cmod C = cmod yx" by (simp add: C_def norm_mult e1)
    also have "(cmod yx)\<^sup>2 = 1 / (?d + t)" unfolding yx_def by (rule normal_relations(2)[OF N t0 t2 dt jk])
    finally show ?thesis .
  qed
  have xye: "xy = e * cnj C"
  proof -
    have "xx * yy = of_real t * (xy * yx)"
      unfolding xx_def yy_def xy_def yx_def by (rule normal_relations(1)[OF N t0 t2 dt jk])
    hence "e * e * of_real ?\<tau> = of_real t * (xy * (e * C))" using A0 unfolding xxe yye yxe by simp
    hence "e * (e * of_real ?\<tau>) = e * (of_real t * (xy * C))" by (simp only: mult_ac)
    hence "e * of_real ?\<tau> = of_real t * (xy * C)" using ee by (metis mult_cancel_left mult_zero_left zero_neq_one)
    hence "of_real t * (e * of_real (1 / (?d + t))) = of_real t * (xy * C)" by (simp add: tau_def mult_ac)
    hence "e * (C * cnj C) = xy * C"
      unfolding C2 by (rule mult_left_cancel[THEN iffD1, rotated]) (use t0 in simp)
    moreover have "C \<noteq> 0"
    proof
      assume "C = 0"
      hence "complex_of_real (1 / (?d + t)) = 0" using C2 by (simp only: mult_zero_left)
      thus False using dt by (simp only: of_real_eq_0_iff) simp
    qed
    ultimately show ?thesis by (simp add: mult_ac)
  qed
  define Z where "Z = (?\<tau> / A - 2 * n * Re C + n\<^sup>2 * A) / (r * r)"
  define s c a b where "s = (A + Z) / 2" and "c = (A - Z) / 2" and "a = (Re C - n * A) / r" and "b = Im C / r"
  have sc: "s + c = A" "s - c = Z" by (simp_all add: s_def c_def field_simps)
  have CR: "C = Complex (Re C) (Im C)" by simp
  have M: "\<forall>\<alpha> \<beta>. (adj (plane n (x j) (y j)) ** plane n (x k) (y k)) $ \<alpha> $ \<beta> = e * pauli_form s a b c $ \<alpha> $ \<beta>"
    unfolding forall_2x2 cinner_plane pauli_form_entries sc
    unfolding xx_def[symmetric] yy_def[symmetric] xy_def[symmetric] yx_def[symmetric] r_def[symmetric]
  proof (intro conjI)
    show "xx = e * Complex A 0" unfolding xxe by (simp add: complex_eq_iff)
    have "cnj C - of_real n * of_real A = of_real r * Complex a (- b)" using r0 by (simp add: complex_eq_iff a_def b_def)
    hence "xy - of_real n * xx = of_real r * (e * Complex a (- b))" unfolding xye xxe by algebra
    thus "(xy - of_real n * xx) / of_real r = e * Complex a (- b)" using r0 by (simp add: field_simps)
    have "C - of_real n * of_real A = of_real r * Complex a b" using r0 by (simp add: complex_eq_iff a_def b_def)
    hence "yx - of_real n * xx = of_real r * (e * Complex a b)" unfolding yxe xxe by algebra
    thus "(yx - of_real n * xx) / of_real r = e * Complex a b" using r0 by (simp add: field_simps)
    have "of_real (?\<tau> / A) - of_real n * C - of_real n * cnj C + of_real n * of_real n * of_real A = of_real (r * r) * Complex Z 0"
      using r0 by (simp add: complex_eq_iff Z_def power2_eq_square)
    hence "yy - of_real n * yx - of_real n * xy + of_real n * of_real n * xx = (of_real r * of_real r) * (e * Complex Z 0)"
      unfolding yye yxe xye xxe of_real_mult[of r r] by algebra
    thus "(yy - of_real n * yx - of_real n * xy + of_real n * of_real n * xx) / (of_real r * of_real r) = e * Complex Z 0"
      using r0 by (simp add: field_simps)
  qed
  have rZ: "r * r * Z = ?\<tau> / A - 2 * n * Re C + n\<^sup>2 * A" using r0 by (simp add: Z_def)
  have ra: "r * a = Re C - n * A" and rb: "r * b = Im C" using r0 by (simp_all add: a_def b_def)
  have An: "A \<noteq> 0" using A0 by linarith
  have AT: "A * (?\<tau> / A) = ?\<tau>" unfolding times_divide_eq_right by (rule nonzero_mult_div_cancel_left[OF An])
  have Cn: "(Re C)\<^sup>2 + (Im C)\<^sup>2 = 1 / (?d + t)" using C2 by (simp add: complex_eq_iff power2_eq_square)
  have F2: "(s + c) * (s + 2 * n * r * a + (2 * n\<^sup>2 - 1) * c) = ?\<tau>"
  proof -
    have "s + 2 * n * r * a + (2 * n\<^sup>2 - 1) * c = n\<^sup>2 * (s + c) + (1 - n\<^sup>2) * (s - c) + 2 * n * (r * a)" by algebra
    also have "\<dots> = ?\<tau> / A" unfolding sc r2[symmetric] rZ ra by (simp add: algebra_simps power2_eq_square)
    finally have z: "s + 2 * n * r * a + (2 * n\<^sup>2 - 1) * c = ?\<tau> / A" .
    show ?thesis unfolding sc z by (rule AT)
  qed
  have "r * r * (a\<^sup>2 + b\<^sup>2 + c\<^sup>2 - s\<^sup>2) = (r * a)\<^sup>2 + (r * b)\<^sup>2 - (s + c) * (r * r * (s - c))" by algebra
  also have "\<dots> = (Re C)\<^sup>2 + (Im C)\<^sup>2 - A * (?\<tau> / A)" unfolding sc rZ ra rb by algebra
  also have "\<dots> = (1 - t) / (?d + t)" unfolding Cn AT unfolding tau_def by (simp add: diff_divide_distrib)
  also have "\<dots> = r * r * (1 / (?d - 1))" unfolding r2 nb(2) using d2 by simp
  finally have "a\<^sup>2 + b\<^sup>2 + c\<^sup>2 - s\<^sup>2 = 1 / (?d - 1)" by (rule mult_left_cancel[THEN iffD1, rotated]) (use r0 in simp)
  hence F1: "a\<^sup>2 + b\<^sup>2 + c\<^sup>2 = 1 / (?d - 1) + s\<^sup>2" by simp
  show ?thesis using e1 F1 M F2 unfolding r_def by blast
qed

subsection \<open>Every decomposition gives a plane family\<close>

lemma plane_isometry:
  assumes N: "cinner u u = 1" "cinner v v = 1" "cinner v u = of_real n" and n: "1 - n\<^sup>2 > 0"
  shows "adj (plane n u v) ** plane n u v = mat 1"
proof -
  have uv: "cinner u v = of_real n" unfolding cinner_commute[of u v] N by simp
  have r: "complex_of_real (sqrt (1 - n\<^sup>2)) * of_real (sqrt (1 - n\<^sup>2)) = 1 - of_real n * of_real n"
    using n by (simp flip: of_real_mult add: power2_eq_square) 
  have r0: "1 - complex_of_real n * of_real n \<noteq> 0"
    using n by (metis less_irrefl of_real_1 of_real_diff of_real_eq_0_iff of_real_mult power2_eq_square)
  show ?thesis
    unfolding matrix_eq_2 cinner_plane N uv r using r0 by (simp add: mat_def)
qed

lemma sum_y_x:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0" and tl: "- 1 \<le> t * real CARD('d)"
  shows "(\<Sum>m\<in>UNIV. y m $ i * cnj (x m $ j)) = (if i = j then of_real (real CARD('d) * nu CARD('d) t) else 0)"
  by (rule sum_x_y[OF normal_decomposition_swap[OF N] dt tl])

lemma plane_sum_products:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and dt: "real CARD('d) + t > 0" and tl: "- 1 \<le> t * real CARD('d)"
  defines "n \<equiv> nu (real CARD('d)) t"
  assumes n: "1 - n\<^sup>2 > 0"
  shows "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ \<beta> * cnj (plane n (x k) (y k) $ i' $ \<beta>'))
      = (if i = i' \<and> \<beta> = \<beta>' then of_nat CARD('d) else 0)"
proof -
  let ?d = "real CARD('d)" and ?r = "complex_of_real (sqrt (1 - n\<^sup>2))" and ?N = "complex_of_real n"
  let ?S = "\<lambda>u v. \<Sum>k\<in>UNIV. u k $ i * cnj (v k $ i')"
  let ?D = "if i = i' then 1 else 0 :: complex"
  have xx: "?S x x = of_real ?d * ?D" using sum_x_x[OF N dt] by simp
  have yy: "?S y y = of_real ?d * ?D" using sum_x_x[OF normal_decomposition_swap[OF N] dt] by simp
  have xy: "?S x y = of_real ?d * ?N * ?D" using sum_x_y[OF N dt tl] by (simp add: n_def)
  have yx: "?S y x = of_real ?d * ?N * ?D" using sum_y_x[OF N dt tl] by (simp add: n_def)
  have r: "?r * ?r = 1 - ?N * ?N" using n by (simp flip: of_real_mult add: power2_eq_square)
  have r0: "?r \<noteq> 0" using n by simp
  have 11: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * cnj (plane n (x k) (y k) $ i' $ 1)) = of_real ?d * ?D"
    unfolding plane_entries by (rule xx)
  have 12: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * cnj (plane n (x k) (y k) $ i' $ 2)) = 0"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * cnj (plane n (x k) (y k) $ i' $ 2)) = (?S x y - ?N * ?S x x) / ?r"
      unfolding plane_entries sum_distrib_left sum_subtractf[symmetric] sum_divide_distrib
      by (intro sum.cong refl) (simp add: right_diff_distrib mult_ac)
    thus ?thesis unfolding xx xy by simp
  qed
  have 21: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * cnj (plane n (x k) (y k) $ i' $ 1)) = 0"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * cnj (plane n (x k) (y k) $ i' $ 1)) = (?S y x - ?N * ?S x x) / ?r"
      unfolding plane_entries sum_distrib_left sum_subtractf[symmetric] sum_divide_distrib
      by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac)
    thus ?thesis unfolding xx yx by simp
  qed
  have 22: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * cnj (plane n (x k) (y k) $ i' $ 2)) = of_real ?d * ?D"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * cnj (plane n (x k) (y k) $ i' $ 2))
        = (?S y y - ?N * ?S x y - ?N * ?S y x + ?N * ?N * ?S x x) / (?r * ?r)"
      unfolding plane_entries sum_distrib_left sum_subtractf[symmetric] sum.distrib[symmetric] sum_divide_distrib
      by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac)
    also have "?S y y - ?N * ?S x y - ?N * ?S y x + ?N * ?N * ?S x x = (?r * ?r) * (of_real ?d * ?D)"
      unfolding xx xy yx yy r by algebra
    finally show ?thesis using r0 by simp
  qed
  show ?thesis
    using exhaust_2[of \<beta>] exhaust_2[of \<beta>'] 11 12 21 22 by (elim disjE) simp_all
qed

lemma plane_sum_minors:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes N: "normal_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)"
    and d: "CARD('d) \<ge> 2" and dt: "real CARD('d) + t > 0" and t2: "t\<^sup>2 \<noteq> 1"
  defines "n \<equiv> nu (real CARD('d)) t"
  shows "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ \<beta> * plane n (x k) (y k) $ j $ \<beta>' * cnj (minor2 (plane n (x k) (y k)) p q))
      = sgn2 \<beta> \<beta>' * of_real (real CARD('d) / (real CARD('d) - 1))
          * ((if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0))"
proof -
  let ?d = "real CARD('d)" and ?r = "complex_of_real (sqrt (1 - n\<^sup>2))" and ?N = "complex_of_real n"
  let ?T = "\<lambda>u v. \<Sum>k\<in>UNIV. u k $ i * v k $ j * cnj (wedge (x k) (y k) p q)"
  let ?D = "(if i = p \<and> j = q then 1 else 0) - (if i = q \<and> j = p then 1 else 0) :: complex"
  let ?g = "?d * (1 - t) / (?d + t)"
  have d2: "2 \<le> ?d" using d by simp
  note nb = nu_bounds[OF d2 t1 tl dt, folded n_def]
  have r: "?r * ?r = of_real (1 - n\<^sup>2)" using nb(3) by (simp flip: of_real_mult)
  have r0: "?r \<noteq> 0" using nb(3) by simp
  have m: "minor2 (plane n (x k) (y k)) p q = wedge (x k) (y k) p q / ?r" for k
    unfolding minor2_def plane_entries wedge_def
    by (simp add: left_diff_distrib right_diff_distrib mult_ac diff_divide_distrib)
  have ws: "wedge v u p q = - wedge u v p q" for u v :: "complex ^ 'd" by (simp add: wedge_def)
  have xx: "?T x x = 0" by (rule sum_xx_wedge[OF N t0 t2 dt tl])
  have "(\<Sum>k\<in>UNIV. y k $ i * y k $ j * cnj (wedge (y k) (x k) p q)) = 0"
    by (rule sum_xx_wedge[OF normal_decomposition_swap[OF N] t0 t2 dt tl])
  hence yy: "?T y y = 0" unfolding ws[of "x _" "y _"] by (simp add: sum_negf)
  have dt': "complex_of_real (?d + t) \<noteq> 0" unfolding of_real_eq_0_iff using dt by linarith
  have xy: "?T x y = of_real ?g * ?D"
  proof -
    have "of_real (?d + t) * ?T x y = of_real (?d + t) * (of_real ?g * ?D)"
      unfolding sum_xy_wedge[OF N] mult.assoc[symmetric] of_real_mult[symmetric] using dt by simp
    thus ?thesis by (rule mult_left_cancel[THEN iffD1, rotated]) (rule dt')
  qed
  have yx: "?T y x = - of_real ?g * ?D"
  proof -
    have "of_real (?d + t) * (\<Sum>k\<in>UNIV. y k $ i * x k $ j * cnj (wedge (y k) (x k) p q)) = of_real (?d + t) * (of_real ?g * ?D)"
      unfolding sum_xy_wedge[OF normal_decomposition_swap[OF N]] mult.assoc[symmetric] of_real_mult[symmetric] using dt by simp
    hence "(\<Sum>k\<in>UNIV. y k $ i * x k $ j * cnj (wedge (y k) (x k) p q)) = of_real ?g * ?D"
      by (rule mult_left_cancel[THEN iffD1, rotated]) (rule dt')
    thus ?thesis unfolding ws[of "x _" "y _"] by (simp add: sum_negf minus_equation_iff)
  qed
  have g: "?g = (1 - n\<^sup>2) * (?d / (?d - 1))" unfolding nb(2) using d2 by simp
  have c: "of_real ?g * ?D = (?r * ?r) * (of_real (?d / (?d - 1)) * ?D)"
    unfolding g r of_real_mult by (simp only: mult.assoc)
  have 11: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * plane n (x k) (y k) $ j $ 1 * cnj (minor2 (plane n (x k) (y k)) p q)) = 0"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * plane n (x k) (y k) $ j $ 1 * cnj (minor2 (plane n (x k) (y k)) p q)) = ?T x x / ?r"
      unfolding plane_entries m sum_divide_distrib by (intro sum.cong refl) simp
    thus ?thesis unfolding xx by simp
  qed
  have 12: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * plane n (x k) (y k) $ j $ 2 * cnj (minor2 (plane n (x k) (y k)) p q))
      = of_real (?d / (?d - 1)) * ?D"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 1 * plane n (x k) (y k) $ j $ 2 * cnj (minor2 (plane n (x k) (y k)) p q))
        = (?T x y - ?N * ?T x x) / (?r * ?r)"
      unfolding plane_entries m sum_distrib_left sum_subtractf[symmetric] sum_divide_distrib
      by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac diff_divide_distrib add_divide_distrib)
    thus ?thesis unfolding xx xy c using r0 by simp
  qed
  have 21: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * plane n (x k) (y k) $ j $ 1 * cnj (minor2 (plane n (x k) (y k)) p q))
      = - (of_real (?d / (?d - 1)) * ?D)"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * plane n (x k) (y k) $ j $ 1 * cnj (minor2 (plane n (x k) (y k)) p q))
        = (?T y x - ?N * ?T x x) / (?r * ?r)"
      unfolding plane_entries m sum_distrib_left sum_subtractf[symmetric] sum_divide_distrib
      by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac diff_divide_distrib add_divide_distrib)
    thus ?thesis unfolding xx yx mult_minus_left c using r0 by simp
  qed
  have 22: "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * plane n (x k) (y k) $ j $ 2 * cnj (minor2 (plane n (x k) (y k)) p q)) = 0"
  proof -
    have "(\<Sum>k\<in>UNIV. plane n (x k) (y k) $ i $ 2 * plane n (x k) (y k) $ j $ 2 * cnj (minor2 (plane n (x k) (y k)) p q))
        = (?T y y - ?N * ?T x y - ?N * ?T y x + ?N * ?N * ?T x x) / (?r * ?r * ?r)"
      unfolding plane_entries m sum_distrib_left sum_subtractf[symmetric] sum.distrib[symmetric] sum_divide_distrib
      by (intro sum.cong refl) (simp add: left_diff_distrib right_diff_distrib mult_ac diff_divide_distrib add_divide_distrib)
    thus ?thesis unfolding xx yy xy yx by simp
  qed
  show ?thesis
    using exhaust_2[of \<beta>] exhaust_2[of \<beta>'] 11 12 21 22 by (elim disjE) (simp_all add: sgn2_def)
qed

theorem plane_family_exists:
  fixes x y :: "'d \<times> 'd \<Rightarrow> complex ^ 'd::finite"
  assumes dec: "square_decomposition t x y" and t0: "t \<noteq> 0" and t1: "t < 1" and tl: "- 1 \<le> t * real CARD('d)" and d: "CARD('d) \<ge> 2"
  shows "\<exists>V :: 'd \<times> 'd \<Rightarrow> complex ^ 2 ^ 'd. plane_family t V"
proof -
  let ?d = "real CARD('d)" and ?n = "nu (real CARD('d)) t"
  have d2: "2 \<le> ?d" using d by simp
  have tm: "- 1 < t"
  proof (rule ccontr)
    assume "\<not> - 1 < t"
    hence "t * ?d \<le> (- 1) * ?d" using d2 by (intro mult_right_mono) auto
    thus False using tl d2 by linarith
  qed
  hence dt: "?d + t > 0" using d2 by linarith
  have t2: "t\<^sup>2 \<noteq> 1" using tm t1 by (auto simp: power2_eq_1_iff)
  note nb = nu_bounds[OF d2 t1 tl dt]
  obtain x' y' :: "'d \<times> 'd \<Rightarrow> complex ^ 'd" where N: "normal_decomposition t x' y'"
    using normal_decomposition_exists[OF dec t0 t1 tl d] by blast
  have "plane_family t (\<lambda>k. plane ?n (x' k) (y' k))"
    unfolding plane_family_def
    using plane_isometry[OF normal_decompositionD(1,2,3)[OF N] nb(3)]
      plane_product[OF N t0 t1 tl d dt t2] plane_sum_products[OF N dt tl nb(3)] plane_sum_minors[OF N t0 t1 tl d dt t2]
    by (intro conjI allI impI) blast+
  thus ?thesis by blast
qed

end
