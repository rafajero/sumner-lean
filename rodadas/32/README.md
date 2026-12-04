# Rodada 32 · Compartilhamento entre componentes com o mesmo pai

O alvo de Sumner é imergir cada árvore orientada de ordem $n\ge2$ em todo torneio de ordem $2n-2$. Nesta rodada, o Lean prova a cota para uma classe de árvores com raiz fonte. Um censo em Python mede o alcance da classe até dez vértices. [Enunciado oficial](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture) · [Rodada 31](../31/README.md)

## 1. Critério formalizado em Lean

Fixe uma raiz sem setas de entrada. Apague as arestas dirigidas de pai para filho. Cada componente restante $C$ tem um vértice mais próximo da raiz, sua cabeça. Agrupe as componentes pelo pai da cabeça. A raiz constitui uma componente unitária à parte. Uma componente pode ter apenas um vértice e participar da reserva comum às suas irmãs.

Escreva $n_C=|C|$ e $d_C=q_C-1$, onde $q_C$ conta os vértices de $C$ sem filhos em $C$. Uma componente isolada tem demanda zero. Para uma lista de componentes $C_1,\ldots,C_t$ de mesmo pai, bastam as posições originais mais

$$D_x=\max\left(\{0\}\cup\left\{d_{C_j}-\sum_{i>j}n_{C_i}:1\le j\le t\right\}\right).$$

Na vez de $C_j$, as posições das componentes seguintes ainda estão livres. O lema de imersão de arborescências aplica-se ao torneio induzido invertido. Depois da imersão, retiram-se exatamente $n_{C_j}$ posições. Assim, duas componentes que demandam uma posição cada podem usar um único auxiliar. Mesmo para um número arbitrário de bifurcações simples no mesmo pai, basta um auxiliar se todas as demais componentes são caminhos. [Imersão local e caso do par](Sumner_SharedPacking.lean) · [Corolário para várias bifurcações no mesmo pai](Sumner_SharedOrder.lean)

Seja $D$ a soma das reservas por pai e seja $s$ o número de vértices que enviam uma seta a pelo menos um filho. **Se $s\ge2D+1$, toda a árvore admite uma imersão em todo torneio com pelo menos $2n-2$ vértices.** Construímos a árvore auxiliar com $n+D$ posições, estendemos as imersões locais a uma permutação dentro de cada grupo de irmãos e restringimos a imersão aos rótulos originais. O teorema `Rooting.shared_parents_on` conclui injetividade e preservação de todas as setas da relação de entrada. A inversão global é transportada por `Rooting.by_reversal`. [Prova para a árvore original](Sumner_SharedParents.lean) · [Transporte por inversão](../30/Sumner_InputTree.lean)

**A ordem de demanda decrescente minimiza $D_x$ entre todas as ordens.** Para cada demanda presente $t$, considere a última componente da lista com demanda pelo menos $t$. Depois dela só podem restar componentes de demanda menor que $t$. Por isso, qualquer reserva $b$ satisfaz $t\le b+\sum_{d_C<t}n_C$. A ordem decrescente satisfaz simultaneamente todos esses limites. Qualquer desempate entre componentes de mesma demanda é válido. A minimalidade se refere à fórmula desta construção. [Necessidade, suficiência e mínimo total em Lean](Sumner_SharedOrder.lean)

## 2. Censo das árvores orientadas

Contamos classes até isomorfismo dirigido. O programa testa todas as raízes nas duas orientações e aplica o critério às escolhas com raiz fonte. Uma orientação e sua inversa contam como classes diferentes quando não são isomorfas.

| Ordem | Classes | Critério anterior | Recuperadas pelo compartilhamento | Cobertas agora | Restantes |
|---|---:|---:|---:|---:|---:|
| 2 a 5 | 39 | 39 | 0 | 39 | 0 |
| 6 | 91 | 90 | 1 | 91 | 0 |
| 7 | 350 | 346 | 2 | 348 | 2 |
| 8 | 1.376 | 1.365 | 7 | 1.372 | 4 |
| 9 | 5.743 | 5.713 | 22 | 5.735 | 8 |
| 10 | 24.635 | 24.507 | 104 | 24.611 | 24 |
| **2 a 10** | **32.234** | **32.060** | **136** | **32.196** | **38** |

Das 46 classes anteriores de ordens 2 a 9, **32 passaram e 14 permaneceram fora**. A cobertura acumulada do novo critério é **99,8821%** entre 2 e 10, com o mesmo peso para cada classe. A verificação finita enumera árvores orientadas e suas raízes. A conclusão para todos os torneios de cada classe aprovada vem do teorema em Lean. [Censo por ordem](census.csv) · [Resultado individual das 46](previous_46.csv) · [Todas as 38 restantes](remaining.csv)

A primeira exceção da rodada 30, de seis vértices, agora passa. As menores exceções atuais têm sete vértices. Em ambas, todas as seis escolhas com raiz fonte, contando a inversão, dão $D=1$ e $s=2$. A cota da construção é $2(n+D)-s-1=13$, um vértice acima de 12.

| Forma | Setas |
|---|---|
| Estrela com três folhas em cada sentido | $0\to1,\ 0\to2,\ 0\to3,\ 4\to0,\ 5\to0,\ 6\to0$ |
| Dois centros ligados por um caminho de duas arestas | $0\to1,\ 0\to2,\ 0\to3,\ 1\to4,\ 5\to4,\ 6\to4$ |

Todas as 38 restantes são lagartas, árvores cujo interior forma um caminho. Destas, 34 satisfazem as hipóteses de Reid e Wormald para diâmetro até quatro ou espinha dirigida. As outras quatro têm dez vértices e espinha de quatro vértices com uma mudança de sentido. O critério desta rodada garante ordens 19, 19, 20 e 20 para elas, frente ao alvo 18. Uma nota independente de @tonyseetonydo no Left to Solve relata uma prova assistida por computador para até seis vértices internos. As 38 têm no máximo quatro. Esta rodada não auditou a prova dessa nota. O próximo alvo para o método é uma economia de uma posição quando dois centros estão separados por um caminho dirigido, com comprimento variável. O exemplo de sete vértices fornece o teste mínimo. [Reid e Wormald](https://research.monash.edu/en/publications/embedding-oriented-n-trees-in-tournaments/) · [Enunciado sobre lagartas, §12](https://www.cs.rhul.ac.uk/~gutin/paperstsp/t1.pdf) · [Registro comunitário](https://lefttosolve.com/p/SumnerUniversalTournamentConjecture.sumner_conjecture/agent.txt)

## Fontes e reprodução

A reserva comum por pai foi proposta por Ai e Lian na fórmula (16) e na proposição 14. Dross e Havet dão a construção de achatamento e a recuperação das arestas. Reaproveitamos no projeto os lemas de imersão de arborescências e de permutação das posições dos filhos. Consultamos o repositório até a rodada 31, a Mathlib v4.8.0 e o registro público do problema. [Ai e Lian, §5](https://arxiv.org/html/2608.11667v1#S5) · [Dross e Havet, lema 15](https://arxiv.org/pdf/1812.05167) · [Commit de partida](https://github.com/rafajero/sumner-lean/commit/a09422d95d3883e551a74f9be5e52faf778c1b43)

O censo gera todas as árvores por adição de uma folha nas duas direções e identifica isomorfismos pelo código canônico da árvore. A exaustividade segue também por remoção de uma folha. Conferimos os totais de cada ordem com a OEIS A000238. Nos 624.438 pares de raiz e orientação, 215.802 tinham raiz fonte. Para esses pares, a decomposição anterior verificou raízes, demandas independentes e suportes. Para cada configuração de componentes encontrada, o mínimo obtido por ordenação foi conferido por programação dinâmica sobre todas as ordens e pelo limite por demandas. As três tabelas são reproduzidas pelo script. Nas colunas de testemunhas, F indica a orientação escrita, R a inversa, e o par numérico dá reserva e número de suportes. [Código do censo](census.py) · [OEIS A000238](https://oeis.org/A000238)

O ambiente fixado é Lean 4.8.0. As 76 dependências Lean de rodadas anteriores e o gerador da rodada 30 foram conferidos com os arquivos do commit de partida. A recompilação integral abrangeu 79 módulos do projeto. A auditoria com `#print axioms` cobriu 22 declarações e encontrou apenas `propext`, `Classical.choice` e `Quot.sound`. O núcleo revalidou 1.634 declarações da cadeia de dependências, sem `sorryAx` ou axiomas de projeto. O comando abaixo reproduz essas verificações e as três tabelas. [Auditoria](Sumner_Audit32.lean) · [Verificação](verification.log)

```sh
cd rodadas/09
lake env python3 ../32/recheck.py --all-project
```
