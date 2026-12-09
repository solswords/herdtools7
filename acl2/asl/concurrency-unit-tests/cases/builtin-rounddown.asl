func main() => integer
begin
    assert RoundDown(-1.5) == -2;
    assert RoundDown(-0.25) == -1;
    assert RoundDown(0.0) == 0;
    assert RoundDown(0.25) == 0;
    assert RoundDown(1.5) == 1;
    assert RoundDown(2.0) == 2;
    return 0;
end;
