theory Stable_Algebras
  imports Generated_Algebras
begin

section \<open>The generated algebras are constant from the power $d+h-2$ on\<close>

lemma adj_zero: "adj 0 = 0"
  by (simp add: adj_def vec_eq_iff)

lemma carried_adj:
  assumes X: "X \<in> range_commutant A i 1" and Y: "Y ** range_projection A (Suc i) = Y" and XY: "\<And>j. A j ** X = Y ** A j ** range_projection A i"
  shows "X ** adj (A a) = range_projection A i ** adj (A a) ** Y"
proof -
  let ?p = "range_projection A i" and ?q = "range_projection A (Suc i)"
  have X': "X ** ?p = X" using X by (simp add: range_commutant_def)
  have "(X ** adj (A a) - ?p ** adj (A a) ** Y) ** A b ** ?p = 0" for b
  proof -
    have "(X ** adj (A a) - ?p ** adj (A a) ** Y) ** A b ** ?p = X ** (adj (A a) ** A b) ** ?p - ?p ** adj (A a) ** (Y ** A b ** ?p)"
      by (simp only: mult_diff matrix_mul_assoc)
    also have "\<dots> = X ** (adj (A a) ** A b) ** ?p - ?p ** (adj (A a) ** A b) ** X" unfolding XY[symmetric] by (simp only: matrix_mul_assoc)
    finally show ?thesis using X products_in_first_system[of A a b] by (simp add: range_commutant_def)
  qed
  hence z: "(X ** adj (A a) - ?p ** adj (A a) ** Y) ** ?q = 0" by (rule zero_on_range)
  have "X ** adj (A a) ** ?q = X ** (?p ** adj (A a) ** ?q)" using X' by (simp only: matrix_mul_assoc)
  also have "\<dots> = X ** adj (A a)" unfolding range_projection_step(2) using X' by (simp only: matrix_mul_assoc)
  finally have "X ** adj (A a) ** ?q = X ** adj (A a)" .
  moreover have "?p ** adj (A a) ** Y ** ?q = ?p ** adj (A a) ** Y" using Y by (simp only: matrix_mul_assoc[symmetric])
  ultimately show ?thesis using z by (simp add: mult_diff)
qed

theorem commutant_recursion:
  assumes ch: "channel A"
  shows "X \<in> range_commutant A i (Suc k) \<longleftrightarrow>
    X \<in> range_commutant A i 1 \<and> (\<exists>Y\<in>range_commutant A (Suc i) k. \<forall>j. A j ** X = Y ** A j ** range_projection A i)"
proof
  let ?p = "range_projection A i" and ?q = "range_projection A (Suc i)"
  {
    assume X: "X \<in> range_commutant A i (Suc k)"
    hence X1: "X \<in> range_commutant A i 1" using range_commutant_antimono[OF ch, of 1 "Suc k" i] by auto
    obtain Y where Y: "?q ** Y = Y" "Y ** ?q = Y" "\<And>j. A j ** X = Y ** A j ** ?p" using carried_exists[OF ch X1] by blast
    note c = carried_adj[OF X1 Y(2,3)]
    have "Y ** T ** ?q = ?q ** T ** Y" if T: "T \<in> power_system A k" for T
    proof -
      define M where "M = Y ** T - T ** Y"
      have "?p ** adj (A a) ** M ** A b ** ?p = 0" for a b
      proof -
        have "?p ** adj (A a) ** M ** A b ** ?p = (?p ** adj (A a) ** Y) ** T ** A b ** ?p - ?p ** adj (A a) ** T ** (Y ** A b ** ?p)"
          unfolding M_def by (simp only: mult_diff matrix_mul_assoc)
        also have "\<dots> = X ** (adj (A a) ** T ** A b) ** ?p - ?p ** (adj (A a) ** T ** A b) ** X"
          unfolding c[symmetric] Y(3)[symmetric] by (simp only: matrix_mul_assoc)
        also have "\<dots> = 0" using X power_system_sandwich[OF T, of a b] unfolding range_commutant_def by simp
        finally show ?thesis .
      qed
      hence 1: "?p ** adj (A a) ** M ** ?q = 0" for a by (rule zero_on_range)
      have "?q ** adj M ** A a ** ?p = 0" for a
        using arg_cong[OF 1[of a], of adj] by (simp add: adj_mult range_projection(1) matrix_mul_assoc adj_zero)
      hence h: "?q ** adj M ** ?q = 0" by (rule zero_on_range)
      have "?q ** M ** ?q = 0" using arg_cong[OF h, of adj] by (simp add: adj_mult range_projection(1) matrix_mul_assoc adj_zero)
      moreover have "?q ** M ** ?q = (?q ** Y) ** T ** ?q - ?q ** T ** (Y ** ?q)" unfolding M_def by (simp only: mult_diff matrix_mul_assoc)
      ultimately show ?thesis unfolding Y(1,2) by simp
    qed
    hence "Y \<in> range_commutant A (Suc i) k" using Y(1,2) by (simp add: range_commutant_def)
    thus "X \<in> range_commutant A i 1 \<and> (\<exists>Y\<in>range_commutant A (Suc i) k. \<forall>j. A j ** X = Y ** A j ** ?p)" using X1 Y(3) by blast
  }
  {
    assume "X \<in> range_commutant A i 1 \<and> (\<exists>Y\<in>range_commutant A (Suc i) k. \<forall>j. A j ** X = Y ** A j ** ?p)"
    then obtain Y where X1: "X \<in> range_commutant A i 1" and Y: "Y \<in> range_commutant A (Suc i) k" and XY: "\<And>j. A j ** X = Y ** A j ** ?p" by blast
    have Y': "?q ** Y = Y" "Y ** ?q = Y" "\<And>T. T \<in> power_system A k \<Longrightarrow> Y ** T ** ?q = ?q ** T ** Y" using Y by (auto simp: range_commutant_def)
    note c = carried_adj[OF X1 Y'(2) XY]
    let ?E = "{T. X ** T ** ?p = ?p ** T ** X}"
    have "power_system A (Suc k) \<subseteq> ?E"
      unfolding power_system.simps
    proof (rule mspace.span_minimal)
      show "mspace.subspace ?E" by (rule mspace.subspaceI) (simp_all add: mult_add mult_mscale)
      show "{adj (A i) ** T ** A j |i j T. T \<in> power_system A k} \<subseteq> ?E"
      proof safe
        fix a b T assume T: "T \<in> power_system A k"
        have "X ** (adj (A a) ** T ** A b) ** ?p = (X ** adj (A a)) ** T ** (A b ** ?p)" by (simp only: matrix_mul_assoc)
        also have "\<dots> = ?p ** adj (A a) ** Y ** T ** (?q ** A b ** ?p)" unfolding c range_projection_step(1) ..
        also have "\<dots> = ?p ** adj (A a) ** (Y ** T ** ?q) ** A b ** ?p" by (simp only: matrix_mul_assoc)
        also have "\<dots> = (?p ** adj (A a) ** ?q) ** T ** (Y ** A b ** ?p)" unfolding Y'(3)[OF T] by (simp only: matrix_mul_assoc)
        also have "\<dots> = ?p ** (adj (A a) ** T ** A b) ** X" unfolding range_projection_step(2) XY[symmetric] by (simp only: matrix_mul_assoc)
        finally show "X ** (adj (A a) ** T ** A b) ** ?p = ?p ** (adj (A a) ** T ** A b) ** X" .
      qed
    qed
    thus "X \<in> range_commutant A i (Suc k)" using X1 unfolding range_commutant_def by blast
  }
qed

lemma range_commutant_corner: "corner_algebra (range_projection A i) (range_commutant A i k)"
  unfolding corner_algebra_def
proof (intro conjI ballI)
  let ?p = "range_projection A i"
  show "mspace.subspace (range_commutant A i k)"
    by (rule mspace.subspaceI) (auto simp: range_commutant_def mult_add mult_mscale)
  show "star_closed (range_commutant A i k)" using compress_adj by (auto simp: star_closed_def)
  show "?p \<in> range_commutant A i k" by (simp add: range_commutant_def range_projection(2))
  show "?p ** X = X" "X ** ?p = X" if "X \<in> range_commutant A i k" for X using that by (simp_all add: range_commutant_def)
  fix X Y assume X: "X \<in> range_commutant A i k" and Y: "Y \<in> range_commutant A i k"
  have "X ** Y ** T ** ?p = ?p ** T ** (X ** Y)" if T: "T \<in> power_system A k" for T
  proof -
    have "X ** Y ** T ** ?p = X ** (Y ** T ** ?p)" by (simp only: matrix_mul_assoc)
    also have "\<dots> = (X ** ?p) ** T ** (?p ** Y)" using Y T by (simp add: range_commutant_def matrix_mul_assoc)
    also have "\<dots> = (X ** T ** ?p) ** Y" using X by (simp add: range_commutant_def matrix_mul_assoc)
    also have "\<dots> = ?p ** T ** X ** Y" using X T by (simp add: range_commutant_def)
    finally show ?thesis by (simp only: matrix_mul_assoc)
  qed
  moreover have "?p ** (X ** Y) = X ** Y" "X ** Y ** ?p = X ** Y"
  proof -
    have "?p ** X = X" "Y ** ?p = Y" using X Y by (simp_all add: range_commutant_def)
    thus "?p ** (X ** Y) = X ** Y" "X ** Y ** ?p = X ** Y" by (simp_all only: matrix_mul_assoc, simp only: matrix_mul_assoc[symmetric])
  qed
  ultimately show "X ** Y \<in> range_commutant A i k" by (simp add: range_commutant_def)
qed

lemma range_dim_projection: "range_dim (range_projection A i) = vec.dim (range_space A i)"
proof -
  have "range (\<lambda>v. range_projection A i *v v) = range_space A i"
  proof
    show "range (\<lambda>v. range_projection A i *v v) \<subseteq> range_space A i" using range_projection(3) by blast
    show "range_space A i \<subseteq> range (\<lambda>v. range_projection A i *v v)"
    proof
      fix v assume "v \<in> range_space A i"
      hence "v = range_projection A i *v v" using range_projection(4) by metis
      thus "v \<in> range (\<lambda>v. range_projection A i *v v)" by (rule range_eqI)
    qed
  qed
  thus ?thesis by (simp add: range_dim_def)
qed

lemma stable_range_commutants:
  assumes ch: "channel A" and e: "range_space A (Suc e) = range_space A e" and h: "h = vec.dim (range_space A e)" and k: "2 * h - 2 \<le> k"
  shows "range_commutant A e k = range_commutant A e (2 * h - 2)"
proof -
  let ?D = "range_commutant A e"
  have next_eq: "range_commutant A (Suc e) = ?D" unfolding range_commutant_def range_projection_def e ..
  have step: "?D (Suc (Suc k)) = ?D (Suc k)" if "?D (Suc k) = ?D k" for k
    using commutant_recursion[OF ch, of _ e "Suc k"] commutant_recursion[OF ch, of _ e k] that unfolding next_eq by blast
  have const: "?D l = ?D k" if "?D (Suc k) = ?D k" "k \<le> l" for k l
  proof -
    have "?D l = ?D k \<and> ?D (Suc l) = ?D l" using that(2)
    proof (induction l rule: dec_induct)
      case base thus ?case using that(1) by simp
    next
      case (step l) thus ?case using \<open>\<And>k. ?D (Suc k) = ?D k \<Longrightarrow> ?D (Suc (Suc k)) = ?D (Suc k)\<close> by auto
    qed
    thus ?thesis by simp
  qed
  have ne: "range_projection A e \<noteq> 0"
  proof
    assume z: "range_projection A e = 0"
    obtain v where v: "v \<in> range_space A e" "v \<noteq> 0" using range_space_nonzero[OF ch] by blast
    show False using range_projection(4)[OF v(1)] v(2) unfolding z by simp
  qed
  have "\<exists>k0\<le>2 * h - 2. ?D (Suc k0) = ?D k0"
  proof (rule ccontr)
    assume n: "\<not> ?thesis"
    define m where "m = 2 * h - 2"
    have s: "?D (Suc j) \<subset> ?D j" if "j \<le> m" for j using n that range_commutant_antimono[OF ch, of j "Suc j" e] by (auto simp: m_def)
    have "Suc m + 1 \<le> 2 * range_dim (range_projection A e) - 1"
    proof (rule strict_chain_bound[where \<B> = "\<lambda>j. ?D (Suc m - j)", OF range_commutant_corner _ ne])
      fix j assume "j < Suc m"
      hence "Suc m - j = Suc (Suc m - Suc j)" "Suc m - Suc j \<le> m" by simp_all
      thus "?D (Suc m - j) \<subset> ?D (Suc m - Suc j)" using s by metis
    qed
    thus False unfolding range_dim_projection h[symmetric] m_def by linarith
  qed
  then obtain k0 where "k0 \<le> 2 * h - 2" "?D (Suc k0) = ?D k0" by blast
  thus ?thesis using const[of k0 k] const[of k0 "2 * h - 2"] k by simp
qed

theorem generated_algebras_constant:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and h: "h = vec.dim (range_space A CARD('d))" and k: "CARD('d) + h - 2 \<le> k"
  shows "generated_algebra (power_system A k) = generated_algebra (power_system A (CARD('d) + h - 2))"
proof -
  have "\<exists>e. range_space A (Suc e) = range_space A e"
  proof (rule ccontr)
    assume "\<not> ?thesis"
    hence "vec.dim (range_space A (Suc CARD('d))) + Suc CARD('d) \<le> CARD('d)" by (intro range_space_dim) blast
    thus False by simp
  qed
  define e where "e = (LEAST e. range_space A (Suc e) = range_space A e)"
  have e: "range_space A (Suc e) = range_space A e" unfolding e_def by (rule LeastI_ex) fact
  have ed: "vec.dim (range_space A e) + e \<le> CARD('d)" by (rule range_space_dim) (use not_less_Least in \<open>auto simp: e_def\<close>)
  have he: "h = vec.dim (range_space A e)" unfolding h using range_space_constant[OF e, of "CARD('d)"] ed by simp
  have "range_space A e \<noteq> {0}" using range_space_nonzero[OF ch, of e] by auto
  hence "vec.dim (range_space A e) \<noteq> 0" using vec.subspace_0[OF subspace_range_space[of A e]] by (auto simp: vec.dim_eq_0)
  hence h1: "h \<ge> 1" unfolding he by linarith
  have down: "range_commutant A (e - j) k = range_commutant A (e - j) (2 * h - 2 + j)" if "j \<le> e" "2 * h - 2 + j \<le> k" for j k
    using that
  proof (induction j arbitrary: k)
    case 0
    hence "2 * h - 2 \<le> k" by simp
    from stable_range_commutants[OF ch e he this] show ?case by (simp only: add_0_right diff_zero)
  next
    case (Suc j)
    then obtain k' where k': "k = Suc k'" "2 * h - 2 + j \<le> k'" by (cases k) auto
    have s: "Suc (e - Suc j) = e - j" using Suc(2) by simp
    have "range_commutant A (e - j) k' = range_commutant A (e - j) (2 * h - 2 + j)" using Suc(2) k'(2) by (intro Suc(1)) simp_all
    thus ?case using commutant_recursion[OF ch, of _ "e - Suc j" k'] commutant_recursion[OF ch, of _ "e - Suc j" "2 * h - 2 + j"]
      unfolding s k'(1) by auto
  qed
  have zero: "range_commutant A 0 k = commutant (power_system A k)" for k
  proof -
    have "range_projection A 0 = mat 1" using range_projection(4)[of _ A 0] by (simp add: matrix_eq)
    thus ?thesis by (simp add: range_commutant_def commutant_def)
  qed
  have c: "commutant (power_system A k) = commutant (power_system A (2 * h - 2 + e))" if "2 * h - 2 + e \<le> k" for k
    using down[of e k] that unfolding zero[symmetric] by simp
  have "2 * h - 2 + e \<le> CARD('d) + h - 2" using ed h1 unfolding he[symmetric] by linarith
  hence "commutant (power_system A k) = commutant (power_system A (CARD('d) + h - 2))" using c[of k] c[of "CARD('d) + h - 2"] k by simp
  moreover have "star_closed (power_system A k)" for k using power_system_adj by (auto simp: star_closed_def)
  ultimately show ?thesis by (simp add: generated_algebra_eq)
qed

corollary generated_algebras_constant_bound:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd"
  assumes ch: "channel A" and k: "2 * CARD('d) - 2 \<le> k"
  shows "generated_algebra (power_system A k) = generated_algebra (power_system A (2 * CARD('d) - 2))"
proof -
  let ?h = "vec.dim (range_space A CARD('d))"
  have "?h \<le> CARD('d)" using vec.dim_subset[of "range_space A CARD('d)" UNIV] unfolding vec_dim_card by blast
  hence n: "CARD('d) + ?h - 2 \<le> 2 * CARD('d) - 2" by linarith
  hence "CARD('d) + ?h - 2 \<le> k" using k by linarith
  thus ?thesis by (rule trans[OF generated_algebras_constant[OF ch refl] sym[OF generated_algebras_constant[OF ch refl n]]])
qed

theorem generated_algebras_agree:
  fixes A :: "'k::finite \<Rightarrow> complex ^ 'd::finite ^ 'd" and B :: "'l::finite \<Rightarrow> complex ^ 'd ^ 'd"
  assumes A: "channel A" and B: "channel B" and e: "\<And>k. 1 \<le> k \<Longrightarrow> k \<le> 2 * CARD('d) - 2 \<Longrightarrow> power_system A k = power_system B k"
  shows "generated_algebra (power_system A k) = generated_algebra (power_system B k)"
proof (cases "k = 0")
  case False
  show ?thesis
  proof (cases "k \<le> 2 * CARD('d) - 2")
    case True thus ?thesis using e[of k] False by simp
  next
    case l: False
    have "2 * CARD('d) - 2 = 0 \<or> power_system A (2 * CARD('d) - 2) = power_system B (2 * CARD('d) - 2)" using e[of "2 * CARD('d) - 2"] by fastforce
    hence "power_system A (2 * CARD('d) - 2) = power_system B (2 * CARD('d) - 2)" by (elim disjE) simp_all
    thus ?thesis using generated_algebras_constant_bound[OF A, of k] generated_algebras_constant_bound[OF B, of k] l by simp
  qed
qed simp

end
