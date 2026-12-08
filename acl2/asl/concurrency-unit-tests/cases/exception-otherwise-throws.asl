type Signal of exception {payload: integer};
type Other of exception {payload: integer};

func main() => integer
begin
    try
        throw Other {payload = 5};
    catch
        when Signal => return 91;
        otherwise => throw Signal {payload = 8};
    end;
end;
