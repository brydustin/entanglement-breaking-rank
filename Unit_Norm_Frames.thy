theory Unit_Norm_Frames
  imports Channel_Paths
begin

section \<open>Spaces of unit norm frames are path connected\<close>

text \<open>The unit vectors $x_1,\dots,x_n$ in $\mathbb C^d$ with a fixed sum $\sum_kx_kx_k^*$ form a path connected set.  For the sum
$\frac nd I$ this is the complex case of Theorem 1.1 of Cahill, Mixon, and Strawn.  The proof here is different.  Let $H$ be the Gram
matrix of one family minus $I$.  The other families correspond to the orthonormal bases $v$ of $\mathbb C^n$ with $v_k^*Hv_k=0$.
Rotations of pairs $v_j,v_k$ move a given vector $e$ with $e^*He=0$ into such a basis.\<close>

subsection \<open>Null bases\<close>

definition null_bases :: "complex ^ 'n::finite ^ 'n \<Rightarrow> ('n \<Rightarrow> complex ^ 'n) set" where
  "null_bases H = {v. (\<forall>i j. cinner (v i) (v j) = (if i = j then 1 else 0)) \<and> (\<forall>i. cinner (v i) (H *v v i) = 0)}"

lemma null_basesD:
  assumes "v \<in> null_bases H"
  shows "cinner (v i) (v j) = (if i = j then 1 else 0)" "cinner (v i) (H *v v i) = 0"
  using assms unfolding null_bases_def by blast+

lemma basis_expansion:
  fixes v :: "'n::finite \<Rightarrow> complex ^ 'n"
  assumes v: "\<And>i j. cinner (v i) (v j) = (if i = j then 1 else 0)"
  shows "e = (\<Sum>k\<in>UNIV. cinner (v k) e *s v k)" and "(\<Sum>k\<in>UNIV. v k $ a * cnj (v k $ b)) = (if a = b then 1 else 0)"
proof -
  define V :: "complex ^ 'n ^ 'n" where "V = (\<chi> i k. v k $ i)"
  have "adj V ** V = mat 1" using v by (simp add: V_def adj_def matrix_matrix_mult_def mat_def vec_eq_iff cinner_def)
  hence "V ** adj V = mat 1" using matrix_left_right_inverse[of "adj V" V] by simp
  hence "(V ** adj V) $ a $ b = mat 1 $ a $ b" for a b by simp
  hence r: "(\<Sum>k\<in>UNIV. v k $ a * cnj (v k $ b)) = (if a = b then 1 else 0)" for a b by (simp add: V_def adj_def matrix_matrix_mult_def mat_def)
  show "(\<Sum>k\<in>UNIV. v k $ a * cnj (v k $ b)) = (if a = b then 1 else 0)" by (rule r)
  have "(\<Sum>k\<in>UNIV. cinner (v k) e *s v k) $ a = e $ a" for a
  proof -
    have "(\<Sum>k\<in>UNIV. cinner (v k) e *s v k) $ a = (\<Sum>k\<in>UNIV. \<Sum>b\<in>UNIV. e $ b * (v k $ a * cnj (v k $ b)))"
      by (simp add: cinner_def sum_distrib_left sum_distrib_right mult_ac)
    also have "\<dots> = (\<Sum>b\<in>UNIV. e $ b * (\<Sum>k\<in>UNIV. v k $ a * cnj (v k $ b)))" unfolding sum_distrib_left by (rule sum.swap)
    also have "\<dots> = e $ a" unfolding r by (simp add: if_distrib[of "(*) _"] cong: if_cong)
    finally show ?thesis .
  qed
  thus "e = (\<Sum>k\<in>UNIV. cinner (v k) e *s v k)" by (simp add: vec_eq_iff)
qed

subsection \<open>Rotations of a pair\<close>

definition rotate_pair :: "'n \<Rightarrow> 'n \<Rightarrow> complex \<Rightarrow> real \<Rightarrow> ('n \<Rightarrow> complex ^ 'd::finite) \<Rightarrow> 'n \<Rightarrow> complex ^ 'd" where
  "rotate_pair j k z r v = (\<lambda>i. if i = j then of_real (cos r) *s v j + (of_real (sin r) * z) *s v k
     else if i = k then - (of_real (sin r) * cnj z) *s v j + of_real (cos r) *s v k else v i)"

lemma rotate_pair_null:
  fixes H :: "complex ^ 'n::finite ^ 'n"
  assumes H: "adj H = H" and v: "v \<in> null_bases H" and jk: "j \<noteq> k" and z: "cnj z * z = 1" and h: "Re (z * cinner (v j) (H *v v k)) = 0"
  shows "rotate_pair j k z r v \<in> null_bases H"
proof -
  note o = null_basesD(1)[OF v] and n = null_basesD(2)[OF v]
  define c where "c = complex_of_real (cos r)"
  define s where "s = complex_of_real (sin r)"
  have cs: "c * c + s * s = 1" "cnj c = c" "cnj s = s"
    unfolding c_def s_def of_real_mult[symmetric] of_real_add[symmetric] by (simp_all add: sin_cos_squared_add3)
  let ?w = "rotate_pair j k z r v"
  have w: "?w j = c *s v j + (s * z) *s v k" "?w k = (- (s * cnj z)) *s v j + c *s v k" "\<And>i. i \<noteq> j \<Longrightarrow> i \<noteq> k \<Longrightarrow> ?w i = v i"
    using jk by (simp_all add: rotate_pair_def c_def s_def)
  note e = cinner_plus cinner_scale_left cinner_scale_right
  define q where "q = cinner (v j) (H *v v k)"
  have q: "cinner (v k) (H *v v j) = cnj q" unfolding q_def cinner_hermitian[OF H, of "v k"] by (rule cinner_commute)
  have q0: "z * q + cnj z * cnj q = 0" using h unfolding q_def[symmetric] by (simp add: complex_eq_iff)
  have jj: "cinner (?w j) (?w j) = 1" and kk: "cinner (?w k) (?w k) = 1" and jk0: "cinner (?w j) (?w k) = 0" and kj0: "cinner (?w k) (?w j) = 0"
  proof -
    have "cinner (?w j) (?w j) = c * c + s * s * (cnj z * z)" unfolding w e o using jk by (simp add: cs algebra_simps)
    thus "cinner (?w j) (?w j) = 1" unfolding z using cs by simp
    have "cinner (?w k) (?w k) = s * s * (cnj z * z) + c * c" unfolding w e o using jk by (simp add: cs algebra_simps)
    thus "cinner (?w k) (?w k) = 1" unfolding z using cs by (simp add: add.commute)
    show "cinner (?w j) (?w k) = 0" "cinner (?w k) (?w j) = 0" unfolding w e o using jk by (simp_all add: cs algebra_simps)
  qed
  have "cinner (?w a) (?w b) = (if a = b then 1 else 0)" for a b
  proof -
    have other: "cinner (?w j) (?w b) = 0" "cinner (?w k) (?w b) = 0" "cinner (?w b) (?w j) = 0" "cinner (?w b) (?w k) = 0" if "b \<noteq> j" "b \<noteq> k" for b
      unfolding w(1,2) w(3)[OF that] e o using that by simp_all
    have rest: "cinner (?w a) (?w b) = (if a = b then 1 else 0)" if "a \<noteq> j" "a \<noteq> k" "b \<noteq> j" "b \<noteq> k" unfolding w(3)[OF that(1,2)] w(3)[OF that(3,4)] by (rule o)
    show ?thesis
      using jj kk jk0 kj0 other rest jk by (cases "a = j"; cases "a = k"; cases "b = j"; cases "b = k") simp_all
  qed
  moreover have "cinner (?w a) (H *v ?w a) = 0" for a
  proof -
    have "cinner (?w j) (H *v ?w j) = c * s * (z * q + cnj z * cnj q)"
      unfolding w matrix_vector_right_distrib matrix_vector_scale e n q q_def[symmetric] by (simp add: cs algebra_simps)
    moreover have "cinner (?w k) (H *v ?w k) = - (c * s * (z * q + cnj z * cnj q))"
      unfolding w matrix_vector_right_distrib matrix_vector_scale e n q q_def[symmetric] by (simp add: cs algebra_simps)
    ultimately show ?thesis unfolding q0 using w(3)[of a] n[of a] by (cases "a = j"; cases "a = k") simp_all
  qed
  ultimately show ?thesis unfolding null_bases_def by blast
qed

lemma rotate_pair_zero: "rotate_pair j k z 0 v = v"
  by (simp add: rotate_pair_def fun_eq_iff)

lemma rotate_pair_continuous: "continuous_on S (\<lambda>r. rotate_pair j k z (r * b) v)"
proof (rule continuous_on_coordinatewise_then_product)
  fix i
  have "continuous_on S (\<lambda>r. \<chi> a. rotate_pair j k z (r * b) v i $ a)"
    by (intro continuous_on_vec_lambda) (cases "i = j"; cases "i = k"; simp add: rotate_pair_def; intro continuous_intros)
  thus "continuous_on S (\<lambda>r. rotate_pair j k z (r * b) v i)" by simp
qed

lemma path_componentI:
  assumes "continuous_on {0..1 :: real} g" "\<And>r. g r \<in> S" "g 0 = a" "g 1 = b"
  shows "path_component S a b"
  unfolding path_component_def path_def path_image_def pathstart_def pathfinish_def using assms by blast

lemma rotate_pair_path:
  assumes "adj H = H" "v \<in> null_bases H" "j \<noteq> k" "cnj z * z = 1" "Re (z * cinner (v j) (H *v v k)) = 0"
  shows "path_component (null_bases H) v (rotate_pair j k z b v)"
  by (rule path_componentI[OF rotate_pair_continuous[where b = b]]) (simp_all add: rotate_pair_null[OF assms] rotate_pair_zero)

lemma phase_exists: "\<exists>z. cnj z * z = 1 \<and> Re (z * q) = 0"
proof (cases "q = 0")
  case False
  define z where "z = \<i> * cnj q / of_real (cmod q)"
  have "cnj z * z = (cnj q * q) / of_real (cmod q * cmod q)" unfolding z_def by (simp add: mult_ac)
  also have "cnj q * q = of_real (cmod q * cmod q)" using complex_norm_square[of q] by (simp add: power2_eq_square mult.commute)
  finally have "cnj z * z = 1" using False by simp
  moreover have "z * q = \<i> * of_real (cmod q)" using complex_norm_square[of q] False by (simp add: z_def power2_eq_square field_simps)
  hence "Re (z * q) = 0" by simp
  ultimately show ?thesis by blast
qed (auto intro: exI[of _ 1])

subsection \<open>Fewer coefficients\<close>

lemma remove_coefficient:
  fixes H :: "complex ^ 'n::finite ^ 'n"
  assumes H: "adj H = H" and v: "v \<in> null_bases H" and jk: "j \<noteq> k"
    and a: "Re (cnj (cinner (v j) e) * cinner (v j) (H *v v k) * cinner (v k) e) = 0"
  shows "\<exists>u. path_component (null_bases H) v u \<and> cinner (u k) e = 0 \<and> (\<forall>i. i \<noteq> j \<longrightarrow> i \<noteq> k \<longrightarrow> u i = v i)"
proof -
  let ?a = "cinner (v j) e" and ?b = "cinner (v k) e" and ?q = "cinner (v j) (H *v v k)"
  have "\<exists>z r. cnj z * z = 1 \<and> Re (z * ?q) = 0 \<and> of_real (sin r) * z * ?a = of_real (cos r) * ?b"
  proof (cases "?a = 0")
    case True
    obtain z where "cnj z * z = 1" "Re (z * ?q) = 0" using phase_exists by blast
    thus ?thesis using True by (intro exI[of _ z] exI[of _ "pi / 2"]) simp
  next
    case a0: False
    show ?thesis
    proof (cases "?b = 0")
      case True
      obtain z where "cnj z * z = 1" "Re (z * ?q) = 0" using phase_exists by blast
      thus ?thesis using True by (intro exI[of _ z] exI[of _ 0]) simp
    next
      case b0: False
      define A where "A = cmod ?a"
      define B where "B = cmod ?b"
      have AB: "0 < A" "0 < B" using a0 b0 by (simp_all add: A_def B_def)
      have sq: "cnj ?a * ?a = of_real (A * A)" "cnj ?b * ?b = of_real (B * B)"
        using complex_norm_square[of ?a] complex_norm_square[of ?b] by (simp_all add: A_def B_def power2_eq_square mult.commute)
      define z where "z = of_real (1 / (A * B)) * (?b * cnj ?a)"
      define p where "p = sqrt (A\<^sup>2 + B\<^sup>2)"
      have p0: "0 < p" unfolding p_def using AB by (simp add: add_pos_pos)
      have "(A / p)\<^sup>2 + (B / p)\<^sup>2 = 1" using p0 AB by (simp add: power_divide add_divide_distrib[symmetric] p_def add_pos_pos)
      then obtain r where r: "A / p = cos r" "B / p = sin r" using sincos_total_2pi by metis
      have "cnj z * z = of_real (1 / (A * B)) * of_real (1 / (A * B)) * ((cnj ?a * ?a) * (cnj ?b * ?b))" unfolding z_def by (simp add: mult_ac)
      also have "\<dots> = of_real (1 / (A * B) * (1 / (A * B)) * (A * A * (B * B)))" unfolding sq by (simp only: of_real_mult)
      also have "\<dots> = 1" using AB by simp
      finally have z1: "cnj z * z = 1" .
      have "z * ?q = of_real (1 / (A * B)) * (cnj ?a * ?q * ?b)" unfolding z_def by (simp only: mult_ac)
      hence z2: "Re (z * ?q) = 0" using a by (simp only: Re_of_real_mult mult_zero_right)
      have "of_real (sin r) * z * ?a = of_real (B / p * (1 / (A * B))) * (?b * (cnj ?a * ?a))" unfolding z_def r(2)[symmetric] of_real_mult by (simp only: mult_ac)
      also have "\<dots> = of_real (B / p * (1 / (A * B)) * (A * A)) * ?b" unfolding sq of_real_mult by (simp only: mult_ac)
      also have "B / p * (1 / (A * B)) * (A * A) = A / p" using AB by simp
      finally show ?thesis unfolding r(1) using z1 z2 by blast
    qed
  qed
  then obtain z r where z: "cnj z * z = 1" "Re (z * ?q) = 0" and r: "of_real (sin r) * z * ?a = of_real (cos r) * ?b" by blast
  have "rotate_pair j k z r v k = (- (of_real (sin r) * cnj z)) *s v j + of_real (cos r) *s v k" using jk by (simp add: rotate_pair_def)
  hence "cinner (rotate_pair j k z r v k) e = 0" using r by (simp add: cinner_plus cinner_diff cinner_scale_left)
  moreover have "rotate_pair j k z r v i = v i" if "i \<noteq> j" "i \<noteq> k" for i using that by (simp add: rotate_pair_def)
  ultimately show ?thesis using rotate_pair_path[OF H v jk z] by blast
qed

lemma both_signs:
  fixes a :: "'n::finite \<Rightarrow> 'n \<Rightarrow> real"
  assumes s: "\<And>j k. a j k = a k j" and d: "\<And>j. a j j = 0" and z: "(\<Sum>j\<in>S. \<Sum>k\<in>S. a j k) = 0" and n: "\<And>j k. j \<in> S \<Longrightarrow> k \<in> S \<Longrightarrow> j \<noteq> k \<Longrightarrow> a j k \<noteq> 0"
    and S: "p \<in> S" "q \<in> S" "p \<noteq> q"
  shows "\<exists>j\<in>S. \<exists>k\<in>S. \<exists>l\<in>S. 0 < a j k \<and> a j l < 0"
proof (rule ccontr)
  assume c: "\<not> ?thesis"
  have pos: "0 < b p q \<Longrightarrow> (\<Sum>j\<in>S. \<Sum>k\<in>S. b j k) \<noteq> 0" if b: "\<And>j k. b j k = b k j" "\<And>j. b j j = 0" "\<And>j k. j \<in> S \<Longrightarrow> k \<in> S \<Longrightarrow> j \<noteq> k \<Longrightarrow> b j k \<noteq> 0"
    "\<And>j k l. j \<in> S \<Longrightarrow> k \<in> S \<Longrightarrow> l \<in> S \<Longrightarrow> 0 < b j k \<Longrightarrow> \<not> b j l < 0" for b :: "'n \<Rightarrow> 'n \<Rightarrow> real"
  proof -
    assume pq: "0 < b p q"
    have row: "0 < b p k" if "k \<in> S" "k \<noteq> p" for k using b(3)[of p k] b(4)[of p q k] S pq that by fastforce
    have nn: "0 \<le> b j k" if jk: "j \<in> S" "k \<in> S" for j k
    proof (cases "j = p \<or> j = k")
      case True thus ?thesis using row[of k] b(2)[of j] jk by (cases "j = k") (auto intro: less_imp_le)
    next
      case False
      hence "0 < b j p" using row[of j] b(1)[of j p] jk by simp
      thus ?thesis using b(4)[of j p k] jk S(1) by force
    qed
    have "0 < (\<Sum>k\<in>S. b p k)" by (rule sum_pos2[of _ q]) (use S pq nn in auto)
    hence "0 < (\<Sum>j\<in>S. \<Sum>k\<in>S. b j k)" by (rule sum_pos2[of _ p, rotated 2]) (use S nn in \<open>auto intro: sum_nonneg\<close>)
    thus ?thesis by simp
  qed
  have "a p q \<noteq> 0" using n S by blast
  moreover have "\<not> 0 < a p q" using pos[of a] s d n z c by blast
  moreover have "\<not> 0 < - a p q"
  proof
    assume "0 < - a p q"
    moreover have "- a j k = - a k j" "- a j j = 0" for j k using s[of j k] d by simp_all
    moreover have "\<not> - a j l < 0" if "j \<in> S" "k \<in> S" "l \<in> S" "0 < - a j k" for j k l using c that by auto
    ultimately have "(\<Sum>j\<in>S. \<Sum>k\<in>S. - a j k) \<noteq> 0" using pos[of "\<lambda>j k. - a j k"] n by (metis (no_types, lifting) neg_equal_0_iff_equal)
    thus False using z by (simp add: sum_negf)
  qed
  ultimately show False by linarith
qed

lemma fewer_coefficients:
  fixes H :: "complex ^ 'n::finite ^ 'n" and v :: "'n \<Rightarrow> complex ^ 'n"
  assumes H: "adj H = H" and v: "v \<in> null_bases H" and e: "cinner e (H *v e) = 0"
    and pq: "cinner (v p) e \<noteq> 0" "cinner (v q) e \<noteq> 0" "p \<noteq> q"
  shows "\<exists>u k. path_component (null_bases H) v u \<and> cinner (v k) e \<noteq> 0 \<and> cinner (u k) e = 0 \<and> (\<forall>i. cinner (v i) e = 0 \<longrightarrow> u i = v i)"
proof -
  define S where "S = {k. cinner (v k) e \<noteq> 0}"
  define a where "a j k = Re (cnj (cinner (v j) e) * cinner (v j) (H *v v k) * cinner (v k) e)" for j k
  have direct: ?thesis if jk: "j \<in> S" "k \<in> S" "j \<noteq> k" "a j k = 0" for j k
  proof -
    obtain u where "path_component (null_bases H) v u" "cinner (u k) e = 0" "\<And>i. i \<noteq> j \<Longrightarrow> i \<noteq> k \<Longrightarrow> u i = v i"
      using remove_coefficient[OF H v jk(3), where e = e] jk(4) unfolding a_def by blast
    moreover have "i \<noteq> j" "i \<noteq> k" if "cinner (v i) e = 0" for i using that jk(1,2) by (auto simp: S_def)
    moreover have "cinner (v k) e \<noteq> 0" using jk(2) by (simp add: S_def)
    ultimately show ?thesis by (intro exI[of _ u] exI[of _ k]) simp
  qed
  show ?thesis
  proof (cases "\<exists>j\<in>S. \<exists>k\<in>S. j \<noteq> k \<and> a j k = 0")
    case True thus ?thesis using direct by blast
  next
    case False
    have sym: "a j k = a k j" for j k
    proof -
      have "cinner (v k) (H *v v j) = cnj (cinner (v j) (H *v v k))" unfolding cinner_hermitian[OF H, of "v k"] by (rule cinner_commute)
      hence "cnj (cinner (v k) e) * cinner (v k) (H *v v j) * cinner (v j) e = cnj (cnj (cinner (v j) e) * cinner (v j) (H *v v k) * cinner (v k) e)" by (simp add: mult_ac)
      from arg_cong[OF this, of Re] show ?thesis unfolding a_def cnj.sel(1) by (rule sym)
    qed
    have diag: "a j j = 0" for j unfolding a_def null_basesD(2)[OF v] by simp
    have "(\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. cnj (cinner (v j) e) * cinner (v j) (H *v v k) * cinner (v k) e) = cinner e (H *v e)"
    proof -
      have x: "e = (\<Sum>k\<in>UNIV. cinner (v k) e *s v k)" by (rule basis_expansion(1)[OF null_basesD(1)[OF v]])
      have l: "H *v (\<Sum>k\<in>K. c k *s v k) = (\<Sum>k\<in>K. c k *s (H *v v k))" for c and K :: "'n set"
        by (induction K rule: infinite_finite_induct) (simp_all add: matrix_vector_right_distrib matrix_vector_scale)
      have r: "cinner y (\<Sum>k\<in>K. c k *s w k) = (\<Sum>k\<in>K. cinner y (w k) * c k)" for y c and w :: "'n \<Rightarrow> complex ^ 'n" and K :: "'n set"
        by (induction K rule: infinite_finite_induct) (simp_all add: cinner_plus cinner_scale_right mult.commute)
      have l2: "cinner (\<Sum>k\<in>K. c k *s w k) y = (\<Sum>k\<in>K. cnj (c k) * cinner (w k) y)" for y c and w :: "'n \<Rightarrow> complex ^ 'n" and K :: "'n set"
        by (induction K rule: infinite_finite_induct) (simp_all add: cinner_plus cinner_scale_left)
      have "cinner e (H *v e) = cinner (\<Sum>k\<in>UNIV. cinner (v k) e *s v k) (H *v (\<Sum>k\<in>UNIV. cinner (v k) e *s v k))" using x by simp
      thus ?thesis unfolding l r l2 sum_distrib_right by (subst sum.swap) simp
    qed
    hence "(\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. a j k) = 0" unfolding e a_def Re_sum[symmetric] by simp
    moreover have "(\<Sum>j\<in>UNIV. \<Sum>k\<in>UNIV. a j k) = (\<Sum>j\<in>S. \<Sum>k\<in>S. a j k)"
    proof -
      have "(\<Sum>k\<in>UNIV. a j k) = (\<Sum>k\<in>S. a j k)" for j by (rule sum.mono_neutral_right) (auto simp: S_def a_def)
      moreover have "(\<Sum>j\<in>UNIV. \<Sum>k\<in>S. a j k) = (\<Sum>j\<in>S. \<Sum>k\<in>S. a j k)" by (rule sum.mono_neutral_right) (auto simp: S_def a_def)
      ultimately show ?thesis by simp
    qed
    ultimately have z: "(\<Sum>j\<in>S. \<Sum>k\<in>S. a j k) = 0" by simp
    have nz: "a j k \<noteq> 0" if "j \<in> S" "k \<in> S" "j \<noteq> k" for j k using False that by blast
    have "p \<in> S" "q \<in> S" "p \<noteq> q" using pq by (simp_all add: S_def)
    from both_signs[where a = a and S = S and p = p and q = q, OF sym diag z nz this]
    obtain j k l where S: "j \<in> S" "k \<in> S" "l \<in> S" and kl: "0 < a j k" "a j l < 0" by blast
    have "j \<noteq> k" using kl(1) diag[of j] by (metis less_irrefl)
    moreover have "j \<noteq> l" using kl(2) diag[of j] by (metis less_irrefl)
    moreover have "k \<noteq> l" using kl by (metis less_asym)
    ultimately have ne: "j \<noteq> k" "j \<noteq> l" "k \<noteq> l" .
    obtain z where z: "cnj z * z = 1" "Re (z * cinner (v k) (H *v v l)) = 0" using phase_exists by blast
    define w where "w r = rotate_pair k l z r v" for r
    define f where "f r = Re (cnj (cinner (v j) e) * cinner (v j) (H *v w r k) * cinner (w r k) e)" for r
    have wk: "w r k = of_real (cos r) *s v k + (of_real (sin r) * z) *s v l" for r by (simp add: w_def rotate_pair_def)
    have f: "f r = Re (cnj (cinner (v j) e) * (of_real (cos r) * cinner (v j) (H *v v k) + of_real (sin r) * z * cinner (v j) (H *v v l))
        * (of_real (cos r) * cinner (v k) e + of_real (sin r) * cnj z * cinner (v l) e))" for r
      unfolding f_def wk matrix_vector_right_distrib matrix_vector_scale cinner_plus cinner_scale_left cinner_scale_right by simp
    have "continuous_on {0..pi / 2} f" unfolding f by (intro continuous_intros)
    moreover have "f 0 = a j k" unfolding f a_def by simp
    moreover have "f (pi / 2) = a j l"
    proof -
      have "f (pi / 2) = Re ((cnj z * z) * (cnj (cinner (v j) e) * cinner (v j) (H *v v l) * cinner (v l) e))" unfolding f by (simp add: mult_ac)
      thus ?thesis unfolding z a_def by simp
    qed
    ultimately obtain r where r: "f r = 0" using IVT2'[of f "pi / 2" 0 0] kl by auto
    have path: "path_component (null_bases H) v (w r)" unfolding w_def by (rule rotate_pair_path[OF H v ne(3) z])
    have wB: "w r \<in> null_bases H" unfolding w_def by (rule rotate_pair_null[OF H v ne(3) z])
    have wi: "w r i = v i" if "i \<noteq> k" "i \<noteq> l" for i using that by (simp add: w_def rotate_pair_def)
    have "Re (cnj (cinner (w r j) e) * cinner (w r j) (H *v w r k) * cinner (w r k) e) = 0" using r unfolding f_def wi[OF ne(1,2)] .
    from remove_coefficient[OF H wB ne(1) this] obtain u where u: "path_component (null_bases H) (w r) u" "cinner (u k) e = 0" "\<And>i. i \<noteq> j \<Longrightarrow> i \<noteq> k \<Longrightarrow> u i = w r i" by blast
    have "u i = v i" if "cinner (v i) e = 0" for i
    proof -
      have "i \<noteq> j" "i \<noteq> k" "i \<noteq> l" using that S by (auto simp: S_def)
      thus ?thesis using u(3) wi by simp
    qed
    thus ?thesis using path_component_trans[OF path u(1)] u(2) S(2) unfolding S_def by blast
  qed
qed

lemma reach_vector:
  fixes H :: "complex ^ 'n::finite ^ 'n"
  assumes H: "adj H = H" and e: "cinner e (H *v e) = 0" "cinner e e = 1" and v: "v \<in> null_bases H"
  shows "\<exists>u k c. path_component (null_bases H) v u \<and> cinner (v k) e \<noteq> 0 \<and> cnj c * c = 1 \<and> u k = c *s e \<and> (\<forall>i. cinner (v i) e = 0 \<longrightarrow> u i = v i)"
  using v
proof (induction "card {k. cinner (v k) e \<noteq> 0}" arbitrary: v rule: less_induct)
  case (less v)
  note x = basis_expansion(1)[OF null_basesD(1)[OF less.prems], of e]
  have "\<exists>p. cinner (v p) e \<noteq> 0"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "e = 0" using x by simp
    thus False using e(2) by simp
  qed
  then obtain p where p: "cinner (v p) e \<noteq> 0" by blast
  show ?case
  proof (cases "\<exists>q. q \<noteq> p \<and> cinner (v q) e \<noteq> 0")
    case True
    then obtain q where "cinner (v q) e \<noteq> 0" "p \<noteq> q" by blast
    from fewer_coefficients[OF H less.prems e(1) p this] obtain w k where w: "path_component (null_bases H) v w" "cinner (v k) e \<noteq> 0" "cinner (w k) e = 0" "\<And>i. cinner (v i) e = 0 \<Longrightarrow> w i = v i" by blast
    have sub: "{k. cinner (w k) e \<noteq> 0} \<subset> {k. cinner (v k) e \<noteq> 0}" using w(2-4) by force
    have "w \<in> null_bases H" using w(1) by (rule path_component_mem(2))
    from less.hyps[OF psubset_card_mono[OF finite sub] this] obtain u k' c where u: "path_component (null_bases H) w u" "cinner (w k') e \<noteq> 0" "cnj c * c = 1" "u k' = c *s e" "\<And>i. cinner (w i) e = 0 \<Longrightarrow> u i = w i" by blast
    have "cinner (v k') e \<noteq> 0" using sub u(2) by blast
    moreover have "u i = v i" if "cinner (v i) e = 0" for i using u(5)[of i] w(4)[OF that] that by simp
    ultimately show ?thesis using path_component_trans[OF w(1) u(1)] u(3,4) by blast
  next
    case False
    let ?b = "cinner (v p) e"
    have "(\<Sum>k\<in>UNIV. cinner (v k) e *s v k) = (\<Sum>k\<in>UNIV. if k = p then ?b *s v p else 0)" using False by (intro sum.cong) auto
    hence ep: "e = ?b *s v p" using x by simp
    have "cinner e e = cnj ?b * ?b * cinner (v p) (v p)" by (subst (1 2) ep) (simp add: cinner_scale_left cinner_scale_right)
    hence b: "cnj ?b * ?b = 1" using e(2) null_basesD(1)[OF less.prems, of p p] by simp
    have "cnj ?b *s e = (cnj ?b * ?b) *s v p" by (subst (2) ep) simp
    hence "v p = cnj ?b *s e" unfolding b by simp
    moreover have "cnj (cnj ?b) * cnj ?b = 1" using b by (simp add: mult.commute)
    moreover have "path_component (null_bases H) v v" using less.prems by (simp add: path_component_refl)
    ultimately show ?thesis using p by blast
  qed
qed

lemma match_vectors:
  fixes H :: "complex ^ 'n::finite ^ 'n"
  assumes H: "adj H = H" and v: "v \<in> null_bases H" and w: "w \<in> null_bases H"
  shows "finite J \<Longrightarrow> \<exists>u. path_component (null_bases H) v u \<and> (\<forall>j\<in>J. \<exists>c. cnj c * c = 1 \<and> u j = c *s w j)"
proof (induction J rule: finite_induct)
  case empty show ?case using v by (intro exI[of _ v]) (simp add: path_component_refl)
next
  case (insert i J)
  then obtain u where u: "path_component (null_bases H) v u" "\<And>j. j \<in> J \<Longrightarrow> \<exists>c. cnj c * c = 1 \<and> u j = c *s w j" by blast
  have uB: "u \<in> null_bases H" using u(1) by (rule path_component_mem(2))
  have J0: "cinner (u j) (w i) = 0" if j: "j \<in> J" for j
  proof -
    obtain c where "u j = c *s w j" using u(2)[OF j] by blast
    thus ?thesis using null_basesD(1)[OF w, of j i] insert(2) j by (auto simp: cinner_scale_left)
  qed
  from reach_vector[OF H null_basesD(2)[OF w, of i] _ uB] null_basesD(1)[OF w, of i i]
  obtain u' k c where u': "path_component (null_bases H) u u'" "cinner (u k) (w i) \<noteq> 0" "cnj c * c = 1" "u' k = c *s w i" "\<And>j. cinner (u j) (w i) = 0 \<Longrightarrow> u' j = u j" by auto
  have kJ: "k \<notin> J" using J0 u'(2) by blast
  have keep: "\<exists>c. cnj c * c = 1 \<and> u' j = c *s w j" if "j \<in> J" for j using u'(5)[OF J0[OF that]] u(2)[OF that] by simp
  have p: "path_component (null_bases H) v u'" by (rule path_component_trans[OF u(1) u'(1)])
  show ?case
  proof (cases "k = i")
    case True thus ?thesis using p keep u'(3,4) by blast
  next
    case False
    have B: "u' \<in> null_bases H" using u'(1) by (rule path_component_mem(2))
    obtain z where z: "cnj z * z = 1" "Re (z * cinner (u' i) (H *v u' k)) = 0" using phase_exists by blast
    let ?x = "rotate_pair i k z (pi / 2) u'"
    have "?x i = (z * c) *s w i" by (simp add: rotate_pair_def u'(4))
    moreover have "cnj (z * c) * (z * c) = (cnj z * z) * (cnj c * c)" by simp
    hence "cnj (z * c) * (z * c) = 1" unfolding z u'(3) by simp
    moreover have "?x j = u' j" if "j \<in> J" for j using that insert(2) kJ by (auto simp: rotate_pair_def)
    ultimately have "\<forall>j\<in>insert i J. \<exists>c. cnj c * c = 1 \<and> ?x j = c *s w j" using keep by (metis insertE)
    moreover have "path_component (null_bases H) v ?x" using path_component_trans[OF p rotate_pair_path[OF H B _ z]] False by blast
    ultimately show ?thesis by blast
  qed
qed

theorem null_bases_path_connected:
  fixes H :: "complex ^ 'n::finite ^ 'n"
  assumes H: "adj H = H"
  shows "path_connected (null_bases H)"
  unfolding path_connected_component
proof (intro ballI)
  fix v w assume v: "v \<in> null_bases H" and w: "w \<in> null_bases H"
  from match_vectors[OF H v w finite_class.finite_UNIV] obtain u c where u: "path_component (null_bases H) v u" and c: "\<And>j. cnj (c j) * c j = 1" "\<And>j. u j = c j *s w j" by (metis UNIV_I)
  have "\<exists>p. c j = cis p" for j
  proof -
    have "complex_of_real ((cmod (c j))\<^sup>2) = of_real 1" using c(1)[of j] unfolding complex_norm_square by (simp add: mult.commute)
    hence "(cmod (c j))\<^sup>2 = 1" unfolding of_real_eq_iff .
    hence "cmod (c j) = 1" using norm_ge_zero[of "c j"] by (auto simp: power2_eq_1_iff)
    hence "c j = cis (Arg (c j))" using rcis_cmod_Arg[of "c j"] by (simp add: rcis_def)
    thus ?thesis by blast
  qed
  then obtain p where p: "\<And>j. c j = cis (p j)" by metis
  have "path_component (null_bases H) w u"
  proof (rule path_componentI)
    show "continuous_on {0..1} (\<lambda>r j. cis (r * p j) *s w j)"
    proof (rule continuous_on_coordinatewise_then_product)
      fix j
      have "continuous_on {0..1} (\<lambda>r. \<chi> a. cis (r * p j) * w j $ a)" by (intro continuous_on_vec_lambda continuous_intros)
      thus "continuous_on {0..1} (\<lambda>r. cis (r * p j) *s w j)" by (simp add: vector_scalar_mult_def)
    qed
    show "(\<lambda>j. cis (r * p j) *s w j) \<in> null_bases H" for r
      unfolding null_bases_def using null_basesD[OF w] by (simp add: matrix_vector_scale cinner_scale_left cinner_scale_right cis_cnj cis_mult)
  qed (auto simp: c(2) p)
  thus "path_component (null_bases H) v w" using path_component_trans[OF u path_component_sym] by blast
qed

subsection \<open>Equal sums give a unitary matrix\<close>

lemma unitary_between:
  fixes a b :: "'i \<Rightarrow> complex ^ 'n::finite"
  assumes G: "\<And>i j. cinner (a i) (a j) = cinner (b i) (b j)"
  shows "finite I \<Longrightarrow> \<exists>U :: complex ^ 'n ^ 'n. (\<forall>x y. cinner (U *v x) (U *v y) = cinner x y) \<and> (\<forall>i\<in>I. U *v a i = b i)"
proof (induction I rule: finite_induct)
  case empty show ?case by (rule exI[of _ "mat 1"]) simp
next
  case (insert i I)
  then obtain U :: "complex ^ 'n ^ 'n" where U: "\<And>x y. cinner (U *v x) (U *v y) = cinner x y" "\<And>j. j \<in> I \<Longrightarrow> U *v a j = b j" by blast
  define s where "s = U *v a i - b i"
  show ?case
  proof (cases "s = 0")
    case True thus ?thesis using U by (intro exI[of _ U]) (auto simp: s_def)
  next
    case False
    define p where "p = cinner s (U *v a i)"
    have n: "cinner (U *v a i) (U *v a i) = cinner (b i) (b i)" unfolding U(1) by (rule G)
    have ss: "cinner s s = p + cnj p"
    proof -
      have "cinner s s = p - cinner s (b i)" unfolding p_def by (subst (2) s_def) (simp add: cinner_diff)
      moreover have "cnj p = cinner (U *v a i) s" unfolding p_def by (rule cinner_commute[symmetric])
      hence "cnj p = - cinner s (b i)" unfolding s_def cinner_diff n by simp
      ultimately show ?thesis by simp
    qed
    have s0: "cinner s s \<noteq> 0" using False cinner_self_zero by blast
    have p0: "p \<noteq> 0" using ss s0 by auto
    have sb: "cinner s (b j) = 0" if "j \<in> I" for j
      unfolding s_def cinner_diff U(2)[OF that, symmetric] unfolding U(1) G unfolding U(2)[OF that] by simp
    define R :: "complex ^ 'n ^ 'n" where "R = mat 1 - mscale (1 / p) (outer s s)"
    have R: "R *v x = x - (cinner s x / p) *s s" for x
      unfolding R_def matrix_vector_mult_diff_rdistrib mscale_vector cinner_outer by simp
    have Ru: "cinner (R *v x) (R *v y) = cinner x y" for x y
    proof -
      have "cinner (R *v x) (R *v y) = cinner x y - cinner x s * cinner s y * (1 / p + 1 / cnj p - cinner s s / (cnj p * p))"
        unfolding R cinner_diff cinner_scale_left cinner_scale_right by (simp add: cinner_commute[of x s] algebra_simps)
      also have "1 / p + 1 / cnj p - cinner s s / (cnj p * p) = 0" unfolding ss using p0 by (simp add: field_simps)
      finally show ?thesis by simp
    qed
    have "R *v (U *v a i) = b i" unfolding R p_def[symmetric] using p0 by (simp add: s_def)
    moreover have "R *v (U *v a j) = b j" if "j \<in> I" for j unfolding U(2)[OF that] R sb[OF that] by simp
    ultimately show ?thesis using Ru U(1) by (intro exI[of _ "R ** U"]) (simp add: matrix_vector_mul_assoc[symmetric])
  qed
qed

subsection \<open>The theorem\<close>

theorem unit_vectors_with_sum_path_connected:
  fixes M :: "complex ^ 'd::finite ^ 'd"
  shows "path_connected {x :: 'n::finite \<Rightarrow> complex ^ 'd. (\<forall>k. cinner (x k) (x k) = 1) \<and> (\<Sum>k\<in>UNIV. outer (x k) (x k)) = M}" (is "path_connected ?F")
  unfolding path_connected_component
proof (intro ballI)
  fix x y assume x: "x \<in> ?F" and y: "y \<in> ?F"
  have x1: "cinner (x k) (x k) = 1" and y1: "cinner (y k) (y k) = 1" for k using x y by blast+
  have eq: "(\<Sum>k\<in>UNIV. x k $ i * cnj (x k $ j)) = M $ i $ j" "(\<Sum>k\<in>UNIV. y k $ i * cnj (y k $ j)) = M $ i $ j" for i j
  proof -
    have "(\<Sum>k\<in>UNIV. outer (x k) (x k)) $ i $ j = M $ i $ j" "(\<Sum>k\<in>UNIV. outer (y k) (y k)) $ i $ j = M $ i $ j" using x y by auto
    thus "(\<Sum>k\<in>UNIV. x k $ i * cnj (x k $ j)) = M $ i $ j" "(\<Sum>k\<in>UNIV. y k $ i * cnj (y k $ j)) = M $ i $ j" by (simp_all add: outer_def)
  qed
  define T where "T v k = (\<Sum>l\<in>UNIV. v k $ l *s x l)" for v :: "'n \<Rightarrow> complex ^ 'n" and k
  define H :: "complex ^ 'n ^ 'n" where "H = (\<chi> l m. cinner (x l) (x m) - (if l = m then 1 else 0))"
  have H: "adj H = H" unfolding H_def adj_def vec_eq_iff vec_lambda_beta complex_cnj_diff cinner_commute[symmetric] by simp
  have form: "cinner (v k) (H *v v k) = cinner (T v k) (T v k) - cinner (v k) (v k)" for v k
  proof -
    have l: "cinner (\<Sum>l\<in>K. c l *s x l) u = (\<Sum>l\<in>K. cnj (c l) * cinner (x l) u)" "cinner u (\<Sum>l\<in>K. c l *s x l) = (\<Sum>l\<in>K. cinner u (x l) * c l)" for c u and K :: "'n set"
      by (induction K rule: infinite_finite_induct) (simp_all add: cinner_plus cinner_scale_left cinner_scale_right mult.commute)
    have "cinner (v k) (H *v v k) = (\<Sum>l\<in>UNIV. \<Sum>m\<in>UNIV. cnj (v k $ l) * cinner (x l) (x m) * v k $ m - (if m = l then cnj (v k $ l) * v k $ m else 0))"
      unfolding cinner_def[of "v k"] matrix_vector_mult_def H_def vec_lambda_beta sum_distrib_left by (intro sum.cong refl) (simp add: algebra_simps)
    also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>m\<in>UNIV. cnj (v k $ l) * cinner (x l) (x m) * v k $ m) - cinner (v k) (v k)"
      unfolding sum_subtractf cinner_def[of "v k"] by simp
    also have "(\<Sum>l\<in>UNIV. \<Sum>m\<in>UNIV. cnj (v k $ l) * cinner (x l) (x m) * v k $ m) = cinner (T v k) (T v k)"
      unfolding T_def l sum_distrib_right by (rule sum.swap)
    finally show ?thesis .
  qed
  have TF: "T v \<in> ?F" if v: "v \<in> null_bases H" for v
  proof -
    have "cinner (T v k) (T v k) = 1" for k using form[of v k] null_basesD[OF v, of k] by simp
    moreover have "(\<Sum>k\<in>UNIV. T v k $ i * cnj (T v k $ j)) = M $ i $ j" for i j
    proof -
      have "(\<Sum>k\<in>UNIV. T v k $ i * cnj (T v k $ j)) = (\<Sum>k\<in>UNIV. \<Sum>l\<in>UNIV. \<Sum>m\<in>UNIV. x l $ i * cnj (x m $ j) * (v k $ l * cnj (v k $ m)))"
        unfolding T_def sum_component vector_smult_component cnj_sum sum_product by (intro sum.cong refl) (simp add: mult_ac)
      also have "\<dots> = (\<Sum>l\<in>UNIV. \<Sum>m\<in>UNIV. \<Sum>k\<in>UNIV. x l $ i * cnj (x m $ j) * (v k $ l * cnj (v k $ m)))" by (rule sum_rotate)
      also have "\<dots> = M $ i $ j"
        unfolding sum_distrib_left[symmetric] basis_expansion(2)[OF null_basesD(1)[OF v]] eq(1)[symmetric] by (simp add: if_distrib[of "(*) _"] cong: if_cong)
      finally show ?thesis .
    qed
    ultimately show ?thesis by (simp add: vec_eq_iff outer_def)
  qed
  define a where "a i = (\<chi> k. cnj (x k $ i))" for i
  define b where "b i = (\<chi> k. cnj (y k $ i))" for i
  have "cinner (a i) (a j) = cinner (b i) (b j)" for i j unfolding cinner_def a_def b_def by (simp add: eq)
  from unitary_between[of a b, OF this finite_class.finite_UNIV] obtain U :: "complex ^ 'n ^ 'n"
    where U: "\<And>u v. cinner (U *v u) (U *v v) = cinner u v" "\<And>i. U *v a i = b i" by blast
  define w where "w k = (\<chi> l. cnj (U $ k $ l))" for k
  have Tw: "T w = y"
  proof
    fix k
    have "cnj (T w k $ i) = cnj (y k $ i)" for i
      using arg_cong[OF U(2)[of i], of "\<lambda>u. u $ k"] by (simp add: T_def w_def a_def b_def matrix_vector_mult_def)
    thus "T w k = y k" by (simp only: complex_cnj_cancel_iff vec_eq_iff) blast
  qed
  have wo: "cinner (w i) (w j) = (if i = j then 1 else 0)" for i j
  proof -
    have "cinner (U *v axis i 1) (U *v axis j 1) = (if i = j then 1 else 0)" for i j unfolding U(1) axis_entry(1) by (simp add: axis_def)
    hence "adj U ** U = mat 1" unfolding axis_entry(2) by (simp add: vec_eq_iff cinner_def adj_def matrix_matrix_mult_def mat_def)
    hence "U ** adj U = mat 1" using matrix_left_right_inverse[of "adj U" U] by simp
    hence "(U ** adj U) $ i $ j = mat 1 $ i $ j" by simp
    thus ?thesis by (simp add: cinner_def w_def adj_def matrix_matrix_mult_def mat_def)
  qed
  have w: "w \<in> null_bases H" unfolding null_bases_def using form[of w] wo by (simp add: Tw y1)
  have Ta: "T (\<lambda>k. axis k 1) = x" unfolding T_def by (simp add: axis_def if_distrib[of "\<lambda>c. c *s _"] cong: if_cong)
  have ao: "cinner (axis i 1) (axis j 1) = (if i = j then 1 else 0 :: complex)" for i j :: 'n unfolding axis_entry(1) by (simp add: axis_def)
  have ax: "(\<lambda>k. axis k 1) \<in> null_bases H" unfolding null_bases_def using form[of "\<lambda>k. axis k 1"] ao by (simp add: Ta x1)
  have cont: "continuous_on UNIV T"
  proof (rule continuous_on_coordinatewise_then_product)
    fix k
    have "continuous_on UNIV (\<lambda>v :: 'n \<Rightarrow> complex ^ 'n. v k)" by (rule continuous_on_product_coordinates)
    hence "continuous_on UNIV (\<lambda>v :: 'n \<Rightarrow> complex ^ 'n. v k $ l)" for l by (rule continuous_on_component)
    hence "continuous_on UNIV (\<lambda>v. \<chi> i. \<Sum>l\<in>UNIV. v k $ l * x l $ i)" by (intro continuous_on_vec_lambda continuous_on_sum continuous_on_mult continuous_on_const)
    moreover have "T v k = (\<chi> i. \<Sum>l\<in>UNIV. v k $ l * x l $ i)" for v by (simp add: T_def vec_eq_iff)
    ultimately show "continuous_on UNIV (\<lambda>v. T v k)" by (simp only:)
  qed
  have "path_component (null_bases H) (\<lambda>k. axis k 1) w" using null_bases_path_connected[OF H] ax w unfolding path_connected_component by blast
  then obtain g where g: "path g" "path_image g \<subseteq> null_bases H" "pathstart g = (\<lambda>k. axis k 1)" "pathfinish g = w" unfolding path_component_def by blast
  have "path (T \<circ> g)" using g(1) continuous_on_subset[OF cont subset_UNIV] by (rule path_continuous_image)
  moreover have "path_image (T \<circ> g) \<subseteq> ?F" using g(2) TF unfolding path_image_compose by blast
  moreover have "pathstart (T \<circ> g) = x" "pathfinish (T \<circ> g) = y" using g(3,4) Ta Tw by (simp_all add: pathstart_def pathfinish_def)
  ultimately show "path_component ?F x y" unfolding path_component_def by blast
qed

text \<open>The complex case of the theorem of Cahill, Mixon, and Strawn.\<close>

corollary unit_norm_tight_frames_path_connected:
  "path_connected {x :: 'n::finite \<Rightarrow> complex ^ 'd::finite. (\<forall>k. cinner (x k) (x k) = 1) \<and>
     (\<Sum>k\<in>UNIV. outer (x k) (x k)) = mat (of_real (real CARD('n) / real CARD('d)))}"
  by (rule unit_vectors_with_sum_path_connected)

end
