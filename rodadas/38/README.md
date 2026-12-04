# Rodada 38 · Primeiras árvores fora dos dois critérios

A menor ordem em que os critérios das rodadas 32 e 36, combinados, deixam árvores de fora é **12**. São 15 classes orientadas, contando árvores isomorfas uma única vez e mantendo distintas as orientações inversas quando não há isomorfismo. O alvo é a imersão em todo torneio de ordem $2n-2$.

| Ordem | Classes pendentes | Passam no critério do pai comum | Recuperadas por um pivô | Recuperadas apenas ao combinar pivôs | Fora dos dois critérios |
|---:|---:|---:|---:|---:|---:|
| 11 | 77.082 | 76.959 | 99 | 24 | 0 |
| 12 | 245.272 | 244.733 | 348 | 176 | 15 |

O recorte contém todas as árvores com até seis vértices internos. Na rodada 33, as outras 31.886 classes de ordem 11 e 246.908 de ordem 12 passaram pelo critério do pai comum. Assim alcançamos todas as 108.968 e 492.180 classes das respectivas ordens. As rodadas 32 e 36 já cobriam as ordens de 2 a 10. As 15 exceções são falhas dos critérios com os limites usados para as florestas. Mat já relata uma verificação computacional da conjectura nessas ordens. [Recorte complementar](../33/deep_census.csv) · [Rodada 36](../36/README.md) · [Trabalho de Mat](https://doi.org/10.5281/zenodo.24636399)

O censo examinou todas as orientações das árvores subjacentes. Conferiu a quantidade de orientações distintas de cada árvore por uma contagem independente baseada nas simetrias dos ramos. Testou todas as raízes e a inversão. Nos casos em que o primeiro critério falhou, recalculou os custos e testou todas as opções de pivô por duas implementações das restrições sobre os graus dos torneios. A coluna de falhas é uma verificação finita em Python. A tabela registra a cobertura pelas regras matemáticas e não constitui uma enumeração verificada pelo núcleo do Lean.

A primeira classe, por número de vértices internos e código canônico, tem quatro folhas que apontam para 0, as arestas $0\to1$ e $0\to2$, três folhas que saem de 1 e duas que saem de 2. Ela e sua inversa têm três vértices internos. As outras 13 têm de quatro a seis. [Contagens por número de vértices internos](shallow_census.csv) · [Todas as 662 falhas do primeiro critério, com rótulos, graus e veredito do segundo](shallow_witnesses.csv)

Para reproduzir, execute `python3 rodadas/38/census_shallow.py --check` a partir da raiz do repositório. O parâmetro `--jobs` permite escolher o número de processos. Os dois arquivos foram gerados e rechecados com números de processos diferentes. [Programa](census_shallow.py) · [Log e hashes SHA-256](verification.log)

Registro no Left to Solve como [nota pública 1233487](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1233486).

Para cada uma das 15 falhas também exibimos um torneio real em que todos os vértices escapam a todos os intervalos de graus testados. Para a primeira, unimos dois torneios cíclicos regulares, de ordens 7 e 15, com todas as setas entre eles indo do menor para o maior. Seus graus de saída são 18 e 7. A inversão dá o segundo exemplo. Para as outras 13, basta apagar um vértice do torneio cíclico regular de ordem 23. Os 22 restantes têm graus 10 e 11. [Construções e verificação das arestas e dos graus](check_obstructions.py)
