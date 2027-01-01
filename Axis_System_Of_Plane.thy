theory Axis_System_Of_Plane
  imports Star_Axes
begin

section \<open>The other planes give an axis system\<close>

definition half_sum :: "('k \<Rightarrow> complex ^ 2 ^ 4) \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> complex ^ 6" where
  "half_sum V i k = (\<chi> j. (wedge (V i) $ j + wedge (V k) $ j) / 2)"

lemma cinner_half_sum: "cinner (half_sum V i k) (half_sum V i l)
    = (cinner (wedge (V i)) (wedge (V i)) + cinner (wedge (V i)) (wedge (V l)) + cinner (wedge (V k)) (wedge (V i)) + cinner (wedge (V k)) (wedge (V l))) / 4"
  unfolding cinner_def half_sum_def sum.distrib[symmetric] sum_divide_distrib by (rule sum.cong[OF refl]) (simp add: field_simps)

lemma bilin_half_sum: "bilin (half_sum V i k) (half_sum V i l)
    = (bilin (wedge (V i)) (wedge (V i)) + bilin (wedge (V i)) (wedge (V l)) + bilin (wedge (V k)) (wedge (V i)) + bilin (wedge (V k)) (wedge (V l))) / 4"
  unfolding bilin_def half_sum_def sum.distrib[symmetric] sum_divide_distrib by (rule sum.cong[OF refl]) (simp add: field_simps)

lemma star_kind:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and k16: "CARD('k) = 16" and st: "\<And>l. l \<noteq> i \<Longrightarrow> e i l = 1"
    and k: "k \<noteq> i" "s i k \<noteq> 0" and l: "l \<noteq> i" "s i l \<noteq> 0" and kl: "k \<noteq> l"
  shows "(\<exists>\<kappa>. e k l = of_real \<kappa> \<and> \<kappa>\<^sup>2 = 1 \<and> tri_m s n l i k = \<kappa> * s i k) \<or>
     (\<exists>\<theta> \<phi>. e k l = - cis (\<phi> + \<theta>) \<and> s i k = cos \<theta> \<and> tri_m s n l i k = - cos \<phi>)"
proof -
  have sli: "s l i \<noteq> 0" using plane_dataD(3)[OF D l(1)[symmetric]] l(2) by simp
  have "e l i = 1" using plane_dataD(2)[OF D l(1)[symmetric]] st[OF l(1)] by simp
  hence t: "tri_phase e i k l = e k l" unfolding tri_phase_def st[OF k(1)] by simp
  have n: "(Re (e k l))\<^sup>2 + (Im (e k l))\<^sup>2 = 1" using plane_dataD(1)[OF D kl] by (simp add: cmod_power2[symmetric])
  have d: "CARD(4) = 4" by simp
  have "s k l \<noteq> 0 \<and> s l i \<noteq> 0 \<or> s l i \<noteq> 0 \<and> s i k \<noteq> 0 \<or> s i k \<noteq> 0 \<and> s k l \<noteq> 0" using sli k(2) by blast
  from two_kinds_planes[OF F D d k16 k(1)[symmetric] kl l(1) this, unfolded t]
  show ?thesis
  proof (elim disjE conjE exE)
    assume a: "Im (e k l) = 0" "tri_m s n l i k = Re (e k l) * s i k"
    have "e k l = of_real (Re (e k l))" using a(1) by (simp add: complex_eq_iff)
    moreover have "(Re (e k l))\<^sup>2 = 1" using n a(1) by simp
    ultimately show ?thesis using a(2) by blast
  next
    fix \<theta>1 \<theta>2 \<theta>3
    assume b: "s i k = cos \<theta>3" "tri_m s n l i k = - cos (\<theta>1 + \<theta>2)" "Re (e k l) = - cos (\<theta>1 + \<theta>2 + \<theta>3)" "Im (e k l) = - sin (\<theta>1 + \<theta>2 + \<theta>3)"
    have "e k l = - cis ((\<theta>1 + \<theta>2) + \<theta>3)" using b(3,4) by (simp add: complex_eq_iff)
    thus ?thesis using b(1,2) by blast
  qed
qed

theorem axis_system_exists:
  fixes V :: "'k::finite \<Rightarrow> complex ^ 2 ^ 4"
  assumes F: "plane_frame V" and D: "plane_data V e s n" and k16: "CARD('k) = 16" and st: "\<And>l. l \<noteq> i \<Longrightarrow> e i l = 1"
    and s1: "\<And>k. k \<noteq> i \<Longrightarrow> \<bar>s i k\<bar> < 1"
  defines "g \<equiv> \<chi> j. sqrt 6 * Re (wedge (V i) $ j)" and "h \<equiv> \<chi> j. sqrt 6 * Im (wedge (V i) $ j)"
  shows "\<exists>a b. axis_system {k. k \<noteq> i \<and> s i k \<noteq> 0} a b g h \<and>
     (\<forall>k. k \<noteq> i \<and> s i k \<noteq> 0 \<longrightarrow> (Im (val g h (a k) * cnj (val g h (b k))))\<^sup>2 = (s i k)\<^sup>2 \<and>
        (\<forall>j. of_real (sqrt 6) * half_sum V i k $ j = val g h (a k) * of_real (a k $ j) + val g h (b k) * of_real (b k $ j)))"
proof -
  let ?w = "\<lambda>k. wedge (V k)" and ?u = "half_sum V i" and ?N = "{k. k \<noteq> i \<and> s i k \<noteq> 0}"
  have SP1: "cinner (?w k) (?w k) = 1" if "k \<noteq> i" for k by (rule star_products(1)[OF F D st that])
  have SP2: "cinner (?w i) (?w k) = - 1 / 3" if "k \<noteq> i" for k by (rule star_products(2)[OF F D st that])
  have SP3: "cinner (?w k) (?w l) = - (e k l)\<^sup>2 / 3" if "k \<noteq> i" "l \<noteq> k" for k l by (rule star_products(3)[OF F D st that])
  have SP4: "(cmod (bilin (?w i) (?w k)))\<^sup>2 = 4 / 9 * (1 - (s i k)\<^sup>2)" if "k \<noteq> i" for k by (rule star_products(4)[OF F D st that])
  have SP5: "cnj (bilin (?w i) (?w k)) * (bilin (?w i) (?w k) + bilin (?w i) (?w l) + bilin (?w k) (?w l))
        = 2 / 9 * (1 - (e k l)\<^sup>2) + 4 / 9 * of_real (s i k) * (e k l * of_real (tri_m s n l i k) - of_real (s i k))" if "k \<noteq> i" "l \<noteq> k" "l \<noteq> i" for k l
    by (rule star_products(5)[OF F D st that])
  have ww: "cinner (?w i) (?w i) = 1" unfolding cinner_wedge plane_frameD(1)[OF F] by (simp add: det2_def mat_def)
  have uu: "cinner (?u k) (?u k) = 1 / 3" if k: "k \<noteq> i" for k
  proof -
    have "cinner (?w k) (?w i) = - 1 / 3" unfolding cinner_commute[of "?w k" "?w i"] SP2[OF k] by simp
    thus ?thesis unfolding cinner_half_sum ww SP1[OF k] SP2[OF k] by simp
  qed
  have bu: "bilin (?u k) (?u k) = bilin (?w i) (?w k) / 2" for k
    unfolding bilin_half_sum bilin_wedge_self bilin_commute[of "?w k" "?w i"] by simp
  have nb: "(cmod (bilin (?u k) (?u k)))\<^sup>2 = (1 - (s i k)\<^sup>2) / 9" if "k \<noteq> i" for k
    unfolding bu norm_divide power_divide SP4[OF that] by simp
  have s2: "(s i k)\<^sup>2 < 1" if "k \<noteq> i" for k using s1[OF that] by (simp add: abs_square_less_1)
  have "\<forall>k. \<exists>p q (a :: real ^ 6) b. k \<in> ?N \<longrightarrow> cmod p = 1 \<and> cmod q = 1 \<and> a \<bullet> a = 1 \<and> b \<bullet> b = 1 \<and> a \<bullet> b = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * ?u k $ j = p * of_real (a $ j) + q * of_real (b $ j)) \<and> (Im (p * cnj q))\<^sup>2 = (s i k)\<^sup>2"
  proof
    fix k
    show "\<exists>p q (a :: real ^ 6) b. k \<in> ?N \<longrightarrow> cmod p = 1 \<and> cmod q = 1 \<and> a \<bullet> a = 1 \<and> b \<bullet> b = 1 \<and> a \<bullet> b = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * ?u k $ j = p * of_real (a $ j) + q * of_real (b $ j)) \<and> (Im (p * cnj q))\<^sup>2 = (s i k)\<^sup>2"
    proof (cases "k \<in> ?N")
      case True
      hence k: "k \<noteq> i" "s i k \<noteq> 0" by blast+
      show ?thesis using vector_axes[OF uu[OF k(1)] nb[OF k(1)] s2[OF k(1)] k(2)] by blast
    qed blast
  qed
  from choice[OF this] obtain p where "\<forall>k. \<exists>q (a :: real ^ 6) b. k \<in> ?N \<longrightarrow> cmod (p k) = 1 \<and> cmod q = 1 \<and> a \<bullet> a = 1 \<and> b \<bullet> b = 1 \<and> a \<bullet> b = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * ?u k $ j = p k * of_real (a $ j) + q * of_real (b $ j)) \<and> (Im (p k * cnj q))\<^sup>2 = (s i k)\<^sup>2" by (elim exE)
  from choice[OF this] obtain q where "\<forall>k. \<exists>(a :: real ^ 6) b. k \<in> ?N \<longrightarrow> cmod (p k) = 1 \<and> cmod (q k) = 1 \<and> a \<bullet> a = 1 \<and> b \<bullet> b = 1 \<and> a \<bullet> b = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * ?u k $ j = p k * of_real (a $ j) + q k * of_real (b $ j)) \<and> (Im (p k * cnj (q k)))\<^sup>2 = (s i k)\<^sup>2" by (elim exE)
  from choice[OF this] obtain a :: "'k \<Rightarrow> real ^ 6" where "\<forall>k. \<exists>b. k \<in> ?N \<longrightarrow> cmod (p k) = 1 \<and> cmod (q k) = 1 \<and> a k \<bullet> a k = 1 \<and> b \<bullet> b = 1 \<and> a k \<bullet> b = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * ?u k $ j = p k * of_real (a k $ j) + q k * of_real (b $ j)) \<and> (Im (p k * cnj (q k)))\<^sup>2 = (s i k)\<^sup>2" by (elim exE)
  from choice[OF this] obtain b :: "'k \<Rightarrow> real ^ 6" where Q: "\<forall>k. k \<in> ?N \<longrightarrow> cmod (p k) = 1 \<and> cmod (q k) = 1 \<and> a k \<bullet> a k = 1 \<and> b k \<bullet> b k = 1 \<and> a k \<bullet> b k = 0 \<and>
     (\<forall>j. of_real (sqrt 6) * ?u k $ j = p k * of_real (a k $ j) + q k * of_real (b k $ j)) \<and> (Im (p k * cnj (q k)))\<^sup>2 = (s i k)\<^sup>2" by (elim exE)
  have q1: "cmod (p k) = 1" "cmod (q k) = 1" "a k \<bullet> a k = 1" "b k \<bullet> b k = 1" "a k \<bullet> b k = 0" "(Im (p k * cnj (q k)))\<^sup>2 = (s i k)\<^sup>2"
    and qu: "of_real (sqrt 6) * ?u k $ j = p k * of_real (a k $ j) + q k * of_real (b k $ j)" if "k \<in> ?N" for k j using Q[rule_format, OF that] by blast+
  have pq0: "Im (p k * cnj (q k)) \<noteq> 0" if "k \<in> ?N" for k using q1(6)[OF that] that by auto
  have r6: "complex_of_real (sqrt 6) * of_real (sqrt 6) = 6" by (simp add: of_real_mult[symmetric] del: of_real_mult)
  define R where "R x = (\<Sum>j\<in>UNIV. of_real (sqrt 6) * ?w i $ j * of_real (x $ j))" for x :: "real ^ 6"
  have val: "val g h x = R x" for x
    unfolding R_def val_def g_def h_def inner_vec_def complex_eq_iff by (simp add: mult_ac)
  have rsum: "(\<Sum>j\<in>UNIV. complex_of_real (x $ j) * of_real (y $ j)) = of_real (x \<bullet> y)" for x y :: "real ^ 6"
    by (simp add: inner_vec_def)
  have lin: "(\<Sum>j\<in>UNIV. (c * of_real (x $ j) + d * of_real (y $ j)) * of_real (z $ j)) = c * of_real (x \<bullet> z) + d * of_real (y \<bullet> z)"
    for c d :: complex and x y z :: "real ^ 6"
    unfolding distrib_right sum.distrib mult.assoc sum_distrib_left[symmetric] rsum ..
  have va: "val g h (a k) = p k \<and> val g h (b k) = q k" if k: "k \<in> ?N" for k
  proof -
    have ki: "k \<noteq> i" using k by blast
    define A B where "A = (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * of_real (a k $ j))" and "B = (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * of_real (b k $ j))"
    have 1: "(\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * ?u k $ j) = 0"
    proof -
      have "(\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * ?u k $ j) = (bilin (?w i) (?w i) - bilin (?w k) (?w k)) / 4"
        unfolding bilin_def half_sum_def sum_subtractf[symmetric] sum_divide_distrib by (rule sum.cong[OF refl]) (simp add: field_simps)
      thus ?thesis unfolding bilin_wedge_self by simp
    qed
    have 2: "(\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * cnj (?u k $ j)) = 0"
    proof -
      have "(\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * cnj (?u k $ j)) = (cinner (?w i) (?w i) - cinner (?w i) (?w k) + cinner (?w k) (?w i) - cinner (?w k) (?w k)) / 4"
        unfolding cinner_def half_sum_def sum_subtractf[symmetric] sum.distrib[symmetric] sum_divide_distrib by (rule sum.cong[OF refl]) (simp add: field_simps)
      thus ?thesis unfolding ww SP1[OF ki] cinner_commute[of "?w k" "?w i"] SP2[OF ki] by simp
    qed
    have "p k * A + q k * B = (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * (of_real (sqrt 6) * ?u k $ j))"
      unfolding A_def B_def qu[OF k] sum_distrib_left sum.distrib[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    also have "\<dots> = of_real (sqrt 6) * (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * ?u k $ j)"
      unfolding sum_distrib_left by (rule sum.cong[OF refl]) (simp only: mult_ac)
    finally have e1: "p k * A + q k * B = 0" unfolding 1 by simp
    have "cnj (p k) * A + cnj (q k) * B = (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * cnj (of_real (sqrt 6) * ?u k $ j))"
      unfolding A_def B_def qu[OF k] sum_distrib_left sum.distrib[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    also have "\<dots> = of_real (sqrt 6) * (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * cnj (?u k $ j))"
      unfolding sum_distrib_left complex_cnj_mult complex_cnj_complex_of_real by (rule sum.cong[OF refl]) (simp only: mult_ac)
    finally have e2: "cnj (p k) * A + cnj (q k) * B = 0" unfolding 2 by simp
    have ne: "p k * cnj (q k) - cnj (p k) * q k \<noteq> 0"
    proof -
      have "p k * cnj (q k) - cnj (p k) * q k = 2 * \<i> * of_real (Im (p k * cnj (q k)))" by (simp add: complex_eq_iff)
      thus ?thesis using pq0[OF k] by (simp only: mult_eq_0_iff of_real_eq_0_iff) simp
    qed
    have "(p k * cnj (q k) - cnj (p k) * q k) * A = 0" "(p k * cnj (q k) - cnj (p k) * q k) * B = 0" using e1 e2 by algebra+
    hence AB: "A = 0" "B = 0" using ne by simp_all
    have R: "R x = (\<Sum>j\<in>UNIV. of_real (sqrt 6) * ?u k $ j * of_real (x $ j)) + of_real (sqrt 6) * (\<Sum>j\<in>UNIV. (?w i $ j - ?u k $ j) * of_real (x $ j))" for x
      unfolding R_def sum_distrib_left sum.distrib[symmetric] by (rule sum.cong[OF refl]) (simp add: algebra_simps)
    have "R (a k) = p k" unfolding R A_def[symmetric] AB qu[OF k] lin using q1(3,5)[OF k] by (simp add: inner_commute)
    moreover have "R (b k) = q k" unfolding R B_def[symmetric] AB qu[OF k] lin using q1(4,5)[OF k] by simp
    ultimately show ?thesis unfolding val by blast
  qed
  have gh: "g \<bullet> g = 3" "h \<bullet> h = 3" "g \<bullet> h = 0"
  proof -
    define rr ii ri where "rr = (\<Sum>j\<in>UNIV. Re (?w i $ j) * Re (?w i $ j))" and "ii = (\<Sum>j\<in>UNIV. Im (?w i $ j) * Im (?w i $ j))" and "ri = (\<Sum>j\<in>UNIV. Re (?w i $ j) * Im (?w i $ j))"
    have "Re (cinner (?w i) (?w i)) = rr + ii" unfolding cinner_def rr_def ii_def by (simp add: sum.distrib)
    moreover have "Re (bilin (?w i) (?w i)) = rr - ii" "Im (bilin (?w i) (?w i)) = 2 * ri"
      unfolding bilin_def rr_def ii_def ri_def by (simp_all add: sum_subtractf sum.distrib sum_distrib_left mult_ac)
    ultimately have v: "rr = 1 / 2" "ii = 1 / 2" "ri = 0" unfolding ww bilin_wedge_self by simp_all
    have t: "(\<Sum>j\<in>UNIV. sqrt 6 * x j * (sqrt 6 * y j)) = 6 * (\<Sum>j\<in>UNIV. x j * y j)" for x y :: "6 \<Rightarrow> real"
    proof -
      have e: "sqrt 6 * x j * (sqrt 6 * y j) = (sqrt 6 * sqrt 6) * (x j * y j)" for j by (simp only: mult_ac)
      show ?thesis unfolding sum_distrib_left e by simp
    qed
    have "g \<bullet> g = 6 * rr" "h \<bullet> h = 6 * ii" "g \<bullet> h = 6 * ri"
      unfolding g_def h_def inner_vec_def rr_def ii_def ri_def t[symmetric] by simp_all
    thus "g \<bullet> g = 3" "h \<bullet> h = 3" "g \<bullet> h = 0" unfolding v by simp_all
  qed
  define W where "W k x = (\<Sum>j\<in>UNIV. of_real (sqrt 6) * ?w k $ j * of_real (x $ j))" for k and x :: "real ^ 6"
  define U where "U k x = (\<Sum>j\<in>UNIV. of_real (sqrt 6) * ?u k $ j * of_real (x $ j))" for k and x :: "real ^ 6"
  have Wi: "W i x = R x" for x unfolding W_def R_def ..
  have UW: "U k x = (R x + W k x) / 2" for k x
    unfolding U_def W_def R_def half_sum_def sum.distrib[symmetric] sum_divide_distrib by (rule sum.cong[OF refl]) (simp add: field_simps)
  note fr = plane_frame_wedge[OF F]
  have f1: "(\<Sum>k\<in>UNIV. W k x * cnj (W k y)) = 16 * of_real (x \<bullet> y)" for x y
  proof -
    have "W k x * cnj (W k y) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. 6 * of_real (x $ a) * of_real (y $ b) * (?w k $ a * cnj (?w k $ b)))" for k
    proof -
      have "W k x * cnj (W k y) = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. (of_real (sqrt 6) * of_real (sqrt 6)) * of_real (x $ a) * of_real (y $ b) * (?w k $ a * cnj (?w k $ b)))"
        unfolding W_def cnj_sum sum_product complex_cnj_mult complex_cnj_complex_of_real by (intro sum.cong[OF refl]) (simp only: mult_ac)
      thus ?thesis unfolding r6 .
    qed
    hence "(\<Sum>k\<in>UNIV. W k x * cnj (W k y)) = (\<Sum>k\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. 6 * of_real (x $ a) * of_real (y $ b) * (?w k $ a * cnj (?w k $ b)))" by simp
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>k\<in>UNIV. 6 * of_real (x $ a) * of_real (y $ b) * (?w k $ a * cnj (?w k $ b)))"
      by (subst sum.swap, rule sum.cong[OF refl], rule sum.swap)
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if a = b then 16 * of_real (x $ a) * of_real (y $ b) else 0)"
      unfolding sum_distrib_left[symmetric] fr by (intro sum.cong[OF refl]) simp
    also have "\<dots> = (\<Sum>a\<in>UNIV. 16 * (of_real (x $ a) * of_real (y $ a)))" by (simp add: mult.assoc)
    finally show ?thesis unfolding sum_distrib_left[symmetric] rsum .
  qed
  have f2: "(\<Sum>k\<in>UNIV - {i}. W k x) = - 5 * R x" for x
  proof -
    have "(\<Sum>k\<in>UNIV. W k x * cinner (?w k) (?w i)) = (\<Sum>k\<in>UNIV. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. of_real (sqrt 6) * of_real (x $ a) * ?w i $ b * (?w k $ a * cnj (?w k $ b)))"
      unfolding W_def cinner_def sum_product by (intro sum.cong[OF refl]) (simp only: mult_ac)
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<Sum>k\<in>UNIV. of_real (sqrt 6) * of_real (x $ a) * ?w i $ b * (?w k $ a * cnj (?w k $ b)))"
      by (subst sum.swap, rule sum.cong[OF refl], rule sum.swap)
    also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if a = b then 8 / 3 * (of_real (sqrt 6) * ?w i $ b * of_real (x $ a)) else 0)"
      unfolding sum_distrib_left[symmetric] fr by (intro sum.cong[OF refl]) simp
    also have "\<dots> = 8 / 3 * R x" unfolding R_def sum_distrib_left by simp
    finally have "(\<Sum>k\<in>UNIV. W k x * cinner (?w k) (?w i)) = 8 / 3 * R x" .
    moreover have "(\<Sum>k\<in>UNIV. W k x * cinner (?w k) (?w i)) = R x + (\<Sum>k\<in>UNIV - {i}. W k x * (- 1 / 3))"
    proof -
      have "(\<Sum>k\<in>UNIV. W k x * cinner (?w k) (?w i)) = W i x * cinner (?w i) (?w i) + (\<Sum>k\<in>UNIV - {i}. W k x * cinner (?w k) (?w i))"
        by (rule sum.remove) simp_all
      moreover have "(\<Sum>k\<in>UNIV - {i}. W k x * cinner (?w k) (?w i)) = (\<Sum>k\<in>UNIV - {i}. W k x * (- 1 / 3))"
      proof (rule sum.cong[OF refl])
        fix k assume "k \<in> UNIV - {i}"
        hence "k \<noteq> i" by blast
        thus "W k x * cinner (?w k) (?w i) = W k x * (- 1 / 3)" unfolding cinner_commute[of "?w k" "?w i"] SP2[OF \<open>k \<noteq> i\<close>] by simp
      qed
      ultimately show ?thesis unfolding ww Wi by simp
    qed
    ultimately have e: "8 / 3 * R x = R x + (\<Sum>k\<in>UNIV - {i}. W k x) * (- 1 / 3)" unfolding sum_distrib_right by simp
    have "(\<Sum>k\<in>UNIV - {i}. W k x) = - 3 * (R x + (\<Sum>k\<in>UNIV - {i}. W k x) * (- 1 / 3)) + 3 * R x" by (simp add: algebra_simps)
    thus ?thesis unfolding e[symmetric] by simp
  qed
  have f3: "(\<Sum>k\<in>UNIV - {i}. U k x * cnj (U k y)) = R x * cnj (R y) + 4 * of_real (x \<bullet> y)" for x y
  proof -
    have c15: "card (UNIV - {i}) = 15" using k16 by (simp add: card_Diff_singleton)
    have "4 * (\<Sum>k\<in>UNIV - {i}. U k x * cnj (U k y))
        = (\<Sum>k\<in>UNIV - {i}. R x * cnj (R y) + R x * cnj (W k y) + W k x * cnj (R y) + W k x * cnj (W k y))"
      unfolding UW sum_distrib_left by (rule sum.cong[OF refl]) (simp add: field_simps)
    also have "\<dots> = 15 * (R x * cnj (R y)) + R x * cnj (\<Sum>k\<in>UNIV - {i}. W k y) + (\<Sum>k\<in>UNIV - {i}. W k x) * cnj (R y) + (\<Sum>k\<in>UNIV - {i}. W k x * cnj (W k y))"
      unfolding sum.distrib cnj_sum sum_distrib_left sum_distrib_right by (simp add: c15)
    also have "(\<Sum>k\<in>UNIV - {i}. W k x * cnj (W k y)) = 16 * of_real (x \<bullet> y) - R x * cnj (R y)"
      unfolding f1[symmetric] by (subst sum.remove[of UNIV i]) (simp_all add: Wi)
    finally have "4 * (\<Sum>k\<in>UNIV - {i}. U k x * cnj (U k y)) = 4 * (R x * cnj (R y) + 4 * of_real (x \<bullet> y))"
      unfolding f2 by (simp add: algebra_simps)
    thus ?thesis by (simp only: mult_cancel_left) simp
  qed
  have UN: "U k x = p k * of_real (a k \<bullet> x) + q k * of_real (b k \<bullet> x)" if "k \<in> ?N" for k x unfolding U_def qu[OF that] lin ..
  have U0: "Im (U k x * cnj (U k y)) = 0" if k: "k \<noteq> i" "s i k = 0" for k x y
  proof -
    obtain \<omega> c and v v' :: "real ^ 6" where o: "cmod \<omega> = 1" and v: "\<And>j. ?u k $ j = \<omega> * Complex (v $ j) (v' $ j)" and v': "v' \<bullet> v' = (1 - c) / 6" and c: "0 < c" "c\<^sup>2 = 1 - (s i k)\<^sup>2"
      using vector_normal_form[OF uu[OF k(1)] nb[OF k(1)] s2[OF k(1)]] by blast
    have "c = 1" using c unfolding k(2) by (simp add: power2_eq_1_iff)
    hence "v' = 0" using v' by simp
    hence Uz: "U k z = \<omega> * of_real (sqrt 6 * (v \<bullet> z))" for z
      unfolding U_def v inner_vec_def of_real_mult of_real_sum sum_distrib_left by (intro sum.cong[OF refl]) (simp add: complex_eq_iff algebra_simps)
    have "U k x * cnj (U k y) = (\<omega> * cnj \<omega>) * of_real (sqrt 6 * (v \<bullet> x) * (sqrt 6 * (v \<bullet> y)))"
      unfolding Uz complex_cnj_mult complex_cnj_complex_of_real of_real_mult by (simp only: mult_ac)
    thus ?thesis unfolding unit_product[OF o] by simp
  qed
  have im: "Im (val g h x * cnj (val g h y)) = (\<Sum>k\<in>?N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y)))" for x y
  proof -
    have "Im (val g h x * cnj (val g h y)) = Im (\<Sum>k\<in>UNIV - {i}. U k x * cnj (U k y))" unfolding val f3 by simp
    also have "\<dots> = (\<Sum>k\<in>UNIV - {i}. Im (U k x * cnj (U k y)))" by (rule Im_sum)
    also have "\<dots> = (\<Sum>k\<in>?N. Im (U k x * cnj (U k y)))" 
    proof (rule sum.mono_neutral_right)
      show "\<forall>k\<in>UNIV - {i} - ?N. Im (U k x * cnj (U k y)) = 0" using U0 by blast
    qed auto
    also have "\<dots> = (\<Sum>k\<in>?N. Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y)))"
    proof (rule sum.cong[OF refl])
      fix k assume k: "k \<in> ?N"
      have i: "Im ((P * of_real r1 + Q * of_real r2) * cnj (P * of_real r3 + Q * of_real r4)) = Im (P * cnj Q) * (r1 * r4 - r2 * r3)" for P Q r1 r2 r3 r4
        by (simp add: algebra_simps)
      show "Im (U k x * cnj (U k y)) = Im (val g h (a k) * cnj (val g h (b k))) * ((a k \<bullet> x) * (b k \<bullet> y) - (b k \<bullet> x) * (a k \<bullet> y))"
        unfolding UN[OF k] i using va[OF k] by simp
    qed
    finally show ?thesis .
  qed
  have pr: "pair_rule (a k \<bullet> a l) (a k \<bullet> b l) (b k \<bullet> a l) (b k \<bullet> b l) (val g h (a k)) (val g h (b k)) (val g h (a l)) (val g h (b l))"
    if k: "k \<in> ?N" and l: "l \<in> ?N" and kl: "k \<noteq> l" for k l
  proof -
    have k': "k \<noteq> i" "s i k \<noteq> 0" and l': "l \<noteq> i" "s i l \<noteq> 0" using k l by blast+
    have sq: "3 * bilin (?w i) (?w k) = (p k)\<^sup>2 + (q k)\<^sup>2" if k: "k \<in> ?N" for k
    proof -
      have "6 * bilin (?u k) (?u k) = (\<Sum>j\<in>UNIV. (of_real (sqrt 6) * ?u k $ j) * (of_real (sqrt 6) * ?u k $ j))"
        unfolding bilin_def sum_distrib_left r6[symmetric] by (rule sum.cong[OF refl]) (simp only: mult_ac)
      also have "\<dots> = (\<Sum>j\<in>UNIV. (p k)\<^sup>2 * (of_real (a k $ j) * of_real (a k $ j)) + (q k)\<^sup>2 * (of_real (b k $ j) * of_real (b k $ j)) + 2 * p k * q k * (of_real (a k $ j) * of_real (b k $ j)))"
        unfolding qu[OF k] by (rule sum.cong[OF refl]) (simp add: power2_eq_square algebra_simps)
      also have "\<dots> = (p k)\<^sup>2 + (q k)\<^sup>2"
        unfolding sum.distrib sum_distrib_left[symmetric] rsum q1(3-5)[OF k] by simp
      finally show ?thesis unfolding bu by simp
    qed
    have b0: "bilin (?w i) (?w k) \<noteq> 0" if "k \<noteq> i" for k using SP4[OF that] s2[OF that] by auto
    have p2: "cmod ((p k)\<^sup>2) = 1" "cmod ((q k)\<^sup>2) = 1" if "k \<in> ?N" for k using q1(1,2)[OF that] by (simp_all add: norm_power)
    define T where "T = bilin (?w i) (?w k) + bilin (?w i) (?w l) + bilin (?w k) (?w l)"
    have T': "T = bilin (?w i) (?w l) + bilin (?w i) (?w k) + bilin (?w l) (?w k)" unfolding T_def bilin_commute[of "?w l" "?w k"] by simp
    obtain X where X: "X \<in> {(p k)\<^sup>2, (q k)\<^sup>2}" "T = 1 / 3 * (1 - (e k l)\<^sup>2) * X"
      using pair_sum_factor[OF p2[OF k] sq[OF k] b0[OF k'(1)] SP4[OF k'(1)] SP5[OF k'(1) kl[symmetric] l'(1), folded T_def] star_kind[OF F D k16 st k' l' kl]] by blast
    obtain Y where Y: "Y \<in> {(p l)\<^sup>2, (q l)\<^sup>2}" "T = 1 / 3 * (1 - (e l k)\<^sup>2) * Y"
      using pair_sum_factor[OF p2[OF l] sq[OF l] b0[OF l'(1)] SP4[OF l'(1)] SP5[OF l'(1) kl k'(1), folded T'] star_kind[OF F D k16 st l' k' kl[symmetric]]] by blast
    have Yc: "(1 - (e k l)\<^sup>2) * X = (1 - (cnj (e k l))\<^sup>2) * Y"
    proof -
      have "1 / 3 * ((1 - (e k l)\<^sup>2) * X) = 1 / 3 * ((1 - (cnj (e k l))\<^sup>2) * Y)"
        using X(2) Y(2) unfolding plane_dataD(2)[OF D kl] by (simp only: mult.assoc)
      thus ?thesis by simp
    qed
    have ex: "(\<Sum>j\<in>UNIV. (c * of_real (a k $ j) + d * of_real (b k $ j)) * (p l * of_real (a l $ j) + q l * of_real (b l $ j)))
        = c * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + d * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l))" for c d
    proof -
      have "(\<Sum>j\<in>UNIV. (c * of_real (a k $ j) + d * of_real (b k $ j)) * (p l * of_real (a l $ j) + q l * of_real (b l $ j)))
          = (\<Sum>j\<in>UNIV. p l * ((c * of_real (a k $ j) + d * of_real (b k $ j)) * of_real (a l $ j)) + q l * ((c * of_real (a k $ j) + d * of_real (b k $ j)) * of_real (b l $ j)))"
        by (rule sum.cong[OF refl]) (simp add: algebra_simps)
      also have "\<dots> = p l * (c * of_real (a k \<bullet> a l) + d * of_real (b k \<bullet> a l)) + q l * (c * of_real (a k \<bullet> b l) + d * of_real (b k \<bullet> b l))"
        unfolding sum.distrib sum_distrib_left[symmetric] lin ..
      finally show ?thesis by (simp add: algebra_simps)
    qed
    have E1: "2 * (cnj (p k) * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + cnj (q k) * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l))) = 1 - (e k l)\<^sup>2"
    proof -
      have "6 * cinner (?u k) (?u l) = (\<Sum>j\<in>UNIV. cnj (of_real (sqrt 6) * ?u k $ j) * (of_real (sqrt 6) * ?u l $ j))"
        unfolding cinner_def sum_distrib_left r6[symmetric] by (rule sum.cong[OF refl]) (simp add: mult_ac)
      also have "\<dots> = cnj (p k) * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + cnj (q k) * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l))"
        unfolding qu[OF k] qu[OF l] complex_cnj_add complex_cnj_mult complex_cnj_complex_of_real ex ..
      finally have e: "cnj (p k) * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + cnj (q k) * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l)) = 6 * cinner (?u k) (?u l)" by (rule sym)
      have "cinner (?w k) (?w i) = - 1 / 3" unfolding cinner_commute[of "?w k" "?w i"] SP2[OF k'(1)] by simp
      thus ?thesis unfolding e cinner_half_sum ww SP2[OF l'(1)] SP3[OF k'(1) kl[symmetric]] by simp
    qed
    have E2: "2 * (p k * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + q k * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l))) = (1 - (e k l)\<^sup>2) * X"
    proof -
      have "6 * bilin (?u k) (?u l) = (\<Sum>j\<in>UNIV. (of_real (sqrt 6) * ?u k $ j) * (of_real (sqrt 6) * ?u l $ j))"
        unfolding bilin_def sum_distrib_left r6[symmetric] by (rule sum.cong[OF refl]) (simp only: mult_ac)
      also have "\<dots> = p k * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + q k * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l))"
        unfolding qu[OF k] qu[OF l] ex ..
      finally have e: "p k * (p l * of_real (a k \<bullet> a l) + q l * of_real (a k \<bullet> b l)) + q k * (p l * of_real (b k \<bullet> a l) + q l * of_real (b k \<bullet> b l)) = 6 * bilin (?u k) (?u l)" by (rule sym)
      have "4 * bilin (?u k) (?u l) = T" unfolding bilin_half_sum bilin_wedge_self T_def bilin_commute[of "?w k" "?w i"] by simp
      hence "2 * (6 * bilin (?u k) (?u l)) = 3 * T" by (simp add: algebra_simps)
      thus ?thesis unfolding e X(2) by simp
    qed
    have v: "val g h (a k) = p k" "val g h (b k) = q k" "val g h (a l) = p l" "val g h (b l) = q l" using va[OF k] va[OF l] by blast+
    show ?thesis unfolding v
      by (rule pair_products[OF q1(1,2)[OF k] q1(1,2)[OF l] plane_dataD(1)[OF D kl] pq0[OF k] pq0[OF l] E1 E2 X(1) Y(1) Yc])
  qed
  have al: "a k \<bullet> a k = 1 \<and> b k \<bullet> b k = 1 \<and> a k \<bullet> b k = 0 \<and> cmod (val g h (a k)) = 1 \<and> cmod (val g h (b k)) = 1 \<and>
        Im (val g h (a k) * cnj (val g h (b k))) \<noteq> 0 \<and> \<bar>Im (val g h (a k) * cnj (val g h (b k)))\<bar> < 1" if k: "k \<in> ?N" for k
  proof -
    have v: "val g h (a k) = p k" "val g h (b k) = q k" using va[OF k] by blast+
    have "(Im (p k * cnj (q k)))\<^sup>2 < 1" unfolding q1(6)[OF k] using s2 k by blast
    hence "\<bar>Im (p k * cnj (q k))\<bar> < 1" by (simp only: abs_square_less_1)
    thus ?thesis unfolding v using q1(1-5)[OF k] pq0[OF k] by blast
  qed
  have "axis_system ?N a b g h" unfolding axis_system_def
    by (intro conjI ballI impI allI) (simp, rule gh, rule gh, rule gh, use al in blast, use al in blast, use al in blast, use al in blast, use al in blast, use al in blast, use al in blast, rule pr, assumption+, rule im)
  moreover have "(Im (val g h (a k) * cnj (val g h (b k))))\<^sup>2 = (s i k)\<^sup>2 \<and>
        (\<forall>j. of_real (sqrt 6) * half_sum V i k $ j = val g h (a k) * of_real (a k $ j) + val g h (b k) * of_real (b k $ j))"
    if "k \<noteq> i \<and> s i k \<noteq> 0" for k
  proof -
    have k: "k \<in> ?N" using that by blast
    have v: "val g h (a k) = p k" "val g h (b k) = q k" using va[OF k] by blast+
    show ?thesis unfolding v using q1(6)[OF k] qu[OF k] by blast
  qed
  ultimately show ?thesis by blast
qed

end
