type Signal of exception {payload: integer};

func main() => integer
begin
    var result: integer = 2;
    try
        result = result + 3;
    catch
        when Signal => assert FALSE;
        otherwise => assert FALSE;
    end;
    assert result == 5;
    return result;
end;
