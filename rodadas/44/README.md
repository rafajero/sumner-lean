# Rodada 44 · Onde os critérios de grau param na ordem 13

Examinamos as **2.266.502** classes de isomorfismo de árvores orientadas de ordem 13, preservando a inversão quando não é isomorfa. O alvo é uma cópia em todo torneio de ordem 24. Oito classes escapam à sequência de testes abaixo. O resultado é uma verificação finita em C++ e Python. Mat já relatava uma prova computacional da conjectura até a ordem 13, com 1.133.602 classes nessa ordem ao identificar também a inversão. [Mat](https://doi.org/10.5281/zenodo.24636399)

| Certificado, na ordem efetiva dos testes | Classes recuperadas | Restantes |
|---|---:|---:|
| Reservas de mesmo pai, rodada 32 | 2.264.563 | 1.939 |
| União dos intervalos de um pivô, rodada 36 | 1.855 | 84 |
| Espinha com quatro grupos de folhas, rodada 43 | 4 | 80 |
| Folhas adiadas no mesmo pai, combinadas com os intervalos | 64 | 16 |
| Grau das duas pontas e Hall para pivôs adjacentes | 6 | 10 |
| Lagartas de Reid e Wormald de diâmetro até quatro ou espinha dirigida | 2 | **8** |

As colunas são incrementais. As 4 classes da espinha contam na primeira etapa em que foram reconhecidas. [Primeiras contagens](screen_counts.csv) · [As 16 últimas e as folgas por pivô](score_gaps.csv) · [Classificação das 16](arc_verdicts.csv) · [Casos clássicos de lagartas](https://www.cs.rhul.ac.uk/home/gutin/paperstsp/t1.pdf)

## Primeira falha na ordem do censo

Ordenamos por número de vértices internos e depois pela codificação canônica. A primeira das oito tem quatro vértices internos. As setas são $0\to1,2$, $3,4,5,6\to0$, $1\to7,8,9$, $2\to10,11$ e $12\to10$. No torneio armazenado, 17 vértices têm grau de saída 8 e sete têm grau 20. Para o pivô 0, são necessários quatro predecessores e dez sucessores. Um vértice de grau 8 tem dois sucessores a menos e um de grau 20 tem um predecessor a menos. A menor falta é uma vaga. Cada outro pivô tem sua própria coluna de custos e sua falta mínima no arquivo de testemunhas. [Testemunhas, custos, déficits e matrizes](arc_gaps.csv)

O teste estático por grau para uma aresta de pivôs só usa os graus das pontas e a partição dos demais vértices nas duas vizinhanças de cada ponta. A união de um subconjunto de portos é limitada inferiormente pelo maior tamanho conhecido quando não contém os dois portos de uma ponta. Quando contém ambos, a união tem os 22 vértices externos. O teste tenta todas as arestas da árvore, ambos os sentidos possíveis no hospedeiro e todos os subconjuntos dos quatro portos. Incluímos os cálculos da seção 5 de Mat e reutilizamos o lema formal de Hall da rodada 39. [Mat](https://doi.org/10.5281/zenodo.24663659) · [Hall formalizado](../39/Sumner_AdjacentHall.lean)

Para cada uma das dez falhas desse teste, fornecemos um torneio explícito em que nenhum certificado baseado nessas cotas de grau funciona. Ao usar as **vizinhanças reais** do mesmo torneio, pelo menos uma escolha satisfaz Hall em cada um dos dez exemplos. Assim, as testemunhas localizam a informação perdida ao passar aos graus. A alegação de universalidade exigiria tratar todo hospedeiro. A recorrência de custos de componentes foi fixada na da rodada 36. Outros limites para as componentes e reservas adaptativas podem aumentar a cobertura.

## Reprodução

A partir da raiz do repositório, execute `python3 rodadas/44/census13.py --check`, `python3 rodadas/44/finish_screen.py --check` e `python3 rodadas/44/check_witnesses.py`. É necessário um compilador C++17. As 1.301 árvores subjacentes são geradas por acréscimo de uma folha, com chave canônica. Para cada uma, testam-se as 4.096 orientações. O total de classes é conferido por contagem independente das simetrias dos ramos. O scanner também reproduz o conjunto completo de exceções ao primeiro critério na ordem 12. Em cada exceção da ordem 13, outra implementação recalcula os custos da raiz em ambas as orientações.

A pontuação de um torneio deve satisfazer as desigualdades de prefixo de Landau e ter soma 276. Entre duas classes de grau, exclui-se cada sentido que realizaria um certificado. O programa examina as multiplicidades restantes e realiza as vitórias em pares livres por caminhos aumentantes. Se os testes de grau falham, o programa devolve uma matriz de torneio, que um segundo verificador confere com operações explícitas de conjuntos. O próximo passo é reservar folhas para os vértices 0 e 1 da primeira exceção. [Log](verification.log)

Registro no Left to Solve como [nota pública 1240505](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1240504).
